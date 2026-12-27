import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s38425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 9076689875064563744782) (lf 57349)) (node (lf 1400875) (lf 1117009263874179139) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848834) (lf 109962840309806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 1130512368053829652) (lf 1990885) (lf 1990885))) (node (node (lf 109960357789828) (lf 3227973) (lf 8707745990788493377558) (lf 109960357789828)) (node (lf 35737416622125) (lf 918844280247222288) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 9298059838636526469184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1130537658700693552) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3219847) (lf 8560172056890246201400) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 10469621788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 139651667968076) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 1130537662727225452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269907) (lf 13087653934) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 9371954882630858309662) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 8781316788803793485836) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597579) (lf 3211543) (lf 8560027921910960783380) (lf 1597579)) (node (lf 59926672416781) (lf 16912449603) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 138550143057966) (lf 5436416071) (lf 5436416071)) (node (lf 7315693605) (lf 1130504671606538262) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3408207) (lf 9076590807967389319204) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 14227767312) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 116561118134336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 1130538758749208632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537312403) (lf 112155286855696) (lf 8707800059272789360708) (lf 10537312403)) (node (lf 12953526455) (lf 8264916051025648255006) (lf 12953526455) (lf 12953526455)) (node (lf 5839151127) (lf 1144050653250650190) (lf 5839151127) (lf 5839151127)) (node (lf 69826975162423) (lf 7305550239107557474312) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960982613777399830) (lf 105558351306816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 8389369885) (lf 828747552983023628) (lf 8389369885) (lf 8389369885)) (node (lf 114852565098911132447113276) (lf 9002839847275296391180) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 130304812916909) (lf 1134993975837704208) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 117659824472116) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1130538756467507222) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204107) (lf 3473755) (lf 8781541981979301953572) (lf 17043571204107)) (node (lf 101716973740197) (lf 6715389547731715719196) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644899552838074382) (lf 112163608428616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983726) (lf 936857584546742342) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777031044682629126) (lf 918841536836894748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 1108007568553853078) (lf 139652339056726) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421719) (lf 7231952413996934955016) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417827) (lf 13422362659) (lf 417827) (lf 417827)) (node (lf 12953559217) (lf 963864884029276204) (lf 12953559217) (lf 12953559217)) (node (lf 6376054863) (lf 1130538755796418572) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 7231799294908138962958) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 8560027923010472411158) (lf 10134560903)) (node (lf 11142328842871013457934) (lf 11677319184) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 5302231115) (lf 112162400469046) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1107975678689460260) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3260783) (lf 8707691961886615994416) (lf 9346855575561)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 15034097864) (lf 9298276015816687157320) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867061) (lf 1130534362313244752) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237141) (lf 1116979577060089886) (lf 1237141) (lf 1237141)) (node (lf 1548349) (lf 963857187447881758) (lf 1548349) (lf 1548349)) (node (lf 1549304248956256328) (lf 698139315229851656) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147509) (lf 9076689871766028861448) (lf 8121147509) (lf 8121147509))) (node (node (lf 12215238790) (lf 116561319460942) (lf 12215238790) (lf 12215238790)) (node (lf 97926681115941660810297348) (lf 98967723868206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 1062934733740933134) (lf 15101321425) (lf 15101321425)) (node (lf 3285391) (lf 8781442890692871716878) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3211535) (lf 6051207677487115059220) (lf 155655)) (node (lf 15772000427) (lf 14362001475) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 954858784151945262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130531059751780372) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3162439) (lf 9076734915458884042774) (lf 9597722763)) (node (lf 35737416622097) (lf 13422362640) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3359103) (lf 8707755016679445807160) (lf 12013723795)) (node (lf 66524279136309) (lf 117658213859356) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206597) (lf 14227767374) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1108016360619688046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606868) (lf 954870335466537012) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 136905708437688) (lf 7305649320498383061004) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 872488965) (lf 3391773) (lf 7305703368091958116372) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 1135043453861691459) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528713) (lf 7896071253637961613364) (lf 4899528713) (lf 4899528713)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3211601) (lf 8560118002699601379364) (lf 112711552835723)) (node (lf 16308953267) (lf 15033171984) (lf 16308953267) (lf 16308953267)) (node (lf 44535523139599) (lf 9150548936441364922432) (lf 44535523139599) (lf 44535523139599)) (node (lf 1067481769849749676) (lf 936856485035114564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537312389) (lf 116553870237712) (lf 9076861041537218084932) (lf 10537312389)) (node (lf 136902151184565) (lf 9371720695450234617886) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986667543) (lf 9298122900026426048596) (lf 7986667543) (lf 7986667543)) (node (lf 113038991888536552793096246) (lf 6493929528659879837704) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095695) (lf 963875879145463872) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 105564659515436) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 891797947766325260) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 7674737324360576057356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074183301) (lf 3375401) (lf 8707800032884510294036) (lf 11074183301)) (node (lf 130303739076749) (lf 900814488306286608) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 9371954894725486215220) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 882795697320525860) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 3162467) (lf 8781587017975575740452) (lf 43432789794827)) (node (lf 134702322573461) (lf 8264916049926136627228) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 1135017065582280776) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 1062958374113345606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 1008913529384468508) (lf 10671546515) (lf 10671546515)) (node (lf 2056381) (lf 7896071241543333707806) (lf 2056381) (lf 2056381)) (node (lf 8120885333) (lf 138553498501216) (lf 8120885333) (lf 8120885333)) (node (lf 140204310323383) (lf 9002839845076273135624) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044026257412) (lf 1144024264971190339) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 116559775957036) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 738675560569667598) (lf 8523603999) (lf 8523603999)) (node (lf 8523817057) (lf 6493992582353198022670) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1171591) (lf 3309881) (lf 7231916392896497319958) (lf 1171591)) (node (lf 131403519221931) (lf 954862082686615568) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 12214452278) (lf 15772246155) (lf 15772246155)) (node (lf 1117020816129425608) (lf 1130511270421233712) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361898505) (lf 3482023) (lf 7674728336952530599984) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151123) (lf 1144026463994495052) (lf 5839151123) (lf 5839151123)) (node (lf 112434676557187077582258228) (lf 1130538760359821392) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1515671) (lf 918841537910636588) (lf 1515671) (lf 1515671)) (node (lf 8389140541) (lf 1134993975838097438) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 738675560167014408) (lf 778315) (lf 778315)) (node (lf 66528440295481) (lf 9003056017858387312648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 126456052433030) (lf 1597518) (lf 126456052433030) (lf 126456052433030)) (node (lf 117111478853765) (lf 100067235512366) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 1098963530759962638) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 7674674275065304383502) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 7674521155976508391444) (lf 1106053)) (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 1144009971320078382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1089999768121016514) (lf 1130534358286712852) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 6789194542823244169252) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 13690830864) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 954868679756595264) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 1130517868027969592) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 85766403489808) (lf 8707800052675719594040) (lf 1220629)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 990909030104334484) (lf 1117010363385823310) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 6493884492663606050824) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12684861581) (lf 13087703092) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 9371729710346070769708) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 1130538755527983112) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 9002749775282748817420) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 7231952420594004721684) (lf 1409392645)) (node (lf 97318390292645) (lf 85767141687312) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 109963242962996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552966797) (lf 3424599) (lf 7305793448880598712356) (lf 112711552966797)) (node (lf 31339638464533) (lf 16912449552) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1062957274601717828) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 286736) (lf 9076861042636729712710) (lf 14295408773)) (node (lf 516157) (lf 7895990176750040891422) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 136353669906516) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 6789194527430081380360) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1581215) (lf 1116998268757762112) (lf 1581215) (lf 1581215)) (node (lf 17114325151) (lf 109962706092076) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 1044920335097200652) (lf 16980353229) (lf 16980353229)) (node (lf 8523800687) (lf 5534689832924518449166) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1105927) (lf 3457325) (lf 9003056024455457079316) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1008900880973791248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 9298276004821570879540) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1130512369127571492) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3211625) (lf 9076843009546522525732) (lf 96217938911371)) (node (lf 134702591025301) (lf 7822230220953321111580) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 9150539933640156676168) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 1130537660177088582) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282224791) (lf 1144000075715338268) (lf 12282224791) (lf 12282224791)) (node (lf 2056383) (lf 9371810767442782191646) (lf 2056383) (lf 2056383)) (node (lf 6510256201) (lf 9372081019704308629600) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968363702) (lf 8707745983091911983112) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 98967590576260) (lf 954875276826345539) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630403) (lf 9150593961442522431532) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 828747553117241358) (lf 17114587351) (lf 17114587351)) (node (lf 8389599297) (lf 7674584203072756809742) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1630343) (lf 3350935) (lf 9076590800270807924758) (lf 1630343)) (node (lf 131403519221903) (lf 100060793061392) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 123157516910646) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355080093896) (lf 1130517867491098672) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 44533509398541) (lf 3162487) (lf 8560181059691454447664) (lf 44533509398541)) (node (lf 12416639127) (lf 109961632350236) (lf 12416639127) (lf 12416639127)) (node (lf 16309215443) (lf 9298113888429124780108) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320661) (lf 1130534363923857512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416360585) (lf 11543273516) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 116558836432926) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 1130504670667014152) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 6493893502061884063756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825508361) (lf 138551552344142) (lf 3825508361) (lf 3825508361)) (node (lf 7822338331541218279556) (lf 7896071250339426730030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 738675560972320788) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 6789140490831622602772) (lf 1138823)) (node (lf 59926403964965) (lf 1135030264486920288) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 9150593962542034059310) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 738675561106538518) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3391821) (lf 8560081973902582349860) (lf 24740957921293)) (node (lf 12886352046) (lf 638992) (lf 12886352046) (lf 12886352046)) (node (lf 121509793800333) (lf 1116998268757852224) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981046450943836164) (lf 100060054863888) (lf 7674737355146901635140) (lf 10182981046450943836164)) (node (lf 11511308769138242404404) (lf 9372080982320913285148) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1098999269653250196) (lf 16643981390) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827109511255) (lf 6051171642093026263048) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 954863182198366262) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 98967589650476) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1130484879725854732) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 7674674273965792755724) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 8781478922788425629716) (lf 4630814725)) (node (lf 103915728511141) (lf 900806791724777488) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047094345) (lf 1008905279020580916) (lf 7047094345) (lf 7047094345)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707914) (lf 3293529) (lf 9002893903664964468772) (lf 918828892453707914)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100948774286038799349235726) (lf 9298276011418640646208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361574202983892762670) (lf 1098986071620747332) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1237015) (lf 139646432993296) (lf 9076861061328427384936) (lf 1237015)) (node (lf 516139) (lf 9371729702649489375262) (lf 516139) (lf 516139)) (node (lf 1108007568553951430) (lf 123159664394326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672183) (lf 8560081958509419560968) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843393) (lf 918844288233209928) (lf 1843393) (lf 1843393)) (node (lf 11806208975238779568176) (lf 8265060173910305767468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 1071941932861472780) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 7674512145478718750734) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 6789140491931134230550) (lf 1543626759)) (node (lf 1433647) (lf 819750793317302288) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 9150449851752004452406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1958119) (lf 1062939682415673380) (lf 1958119) (lf 1958119))) (node (node (lf 95667109314694) (lf 3244397) (lf 7231952435987167510576) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 7527091322972686172188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502259728) (lf 9150593976835685220424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16309182643) (lf 1130531063778312272) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 963857187447791646) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 112160789856286) (lf 1400987) (lf 1400987)) (node (lf 12691900407449786155080) (lf 698134917183275016) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372058511608756486326) (lf 7674737322161552801800) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1026919682631049348) (lf 1117004865827602499) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 138550008840236) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 1130512367651176462) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 6789194530728616263694) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 3506497) (lf 8560117995003019984918) (lf 4899086345)) (node (lf 16040452239) (lf 1008911876090232848) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 136351656640566) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 1130533260654116912) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605750796) (lf 3309943) (lf 9003056039848619868208) (lf 10035389090457605750796)) (node (lf 16577388723) (lf 8265060165114212745244) (lf 16577388723) (lf 16577388723)) (node (lf 5704933445) (lf 9150593979034708475980) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028069) (lf 1130538761970434152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 237595) (lf 1144008871808360492) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 9150548917749667250206) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 1130512367248523272) (lf 1827027) (lf 1827027)) (node (lf 991289) (lf 6051198665889813790732) (lf 991289) (lf 991289))) (node (node (lf 7046897713) (lf 963886874261880899) (lf 7046897713) (lf 7046897713)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 1130504671472320532) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 9076680867865308987406) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 8560226076996030562318) (lf 90117)) (node (lf 3154485291) (lf 1117009268907638868) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 9298059828740921819182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 936833944576983060) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3260741) (lf 8781532967083465801750) (lf 1138699)) (node (lf 26941189365777) (lf 109956397858832) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 918839882334961728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1107982275759226928) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3391869) (lf 8707746009480191049784) (lf 10134659219)) (node (lf 1515577) (lf 8265096193911231774748) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 9298276018015710412876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641074869) (lf 1108015261108060268) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269899) (lf 1135002771931029550) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 136350046027806) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 6051207673089068548108) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597587) (lf 3277079) (lf 8707601874500905631764) (lf 1597587)) (node (lf 59927477723173) (lf 16913031292) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 139649654702126) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 882790749182656534) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 7231952429390097743908) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1117009263874179088) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 9150539929242110165056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 891820488761327684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147925139) (lf 112163272884240) (lf 9002947964452679057476) (lf 12147925139)) (node (lf 136902151184567) (lf 94568603549726) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054807) (lf 1144052852273938510) (lf 6376054807) (lf 6376054807)) (node (lf 69826975031351) (lf 7674485120582419595272) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 107215269249088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 1130504670935449612) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527069) (lf 9076626823570268815372) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 8781532965983954173972) (lf 10000375941)) (node (lf 130304007577741) (lf 1144001175226662928) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 9150548929844295155764) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 792723704772952100) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3539291) (lf 9076689887159191650340) (lf 25840603766799)) (node (lf 134702591025331) (lf 7527046286976412385308) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 9298077857433082495048) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 1130517868967493702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777044239291965458) (lf 85767142006812) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548467) (lf 100066161770526) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 9298276023513268551766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 7305739390291907379208) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 11543363628) (lf 12953526449) (lf 12953526449)) (node (lf 6376054815) (lf 698139315632504846) (lf 6376054815) (lf 6376054815)) (node (lf 8523849849) (lf 7674521152677973508110) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1122439) (lf 3424565) (lf 8781388851895389683734) (lf 1122439)) (node (lf 91277957943850287122169870) (lf 1116988373152940048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99740291179273090748661770) (lf 954863182198456374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 828759098861748272) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175854093) (lf 3285391) (lf 9002839867066505691184) (lf 26939175854093)) (node (lf 65424767508503) (lf 8265006121918684200988) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 9372062992111659581512) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 1098992668690514000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659209) (lf 1134993975838007326) (lf 10134659209) (lf 10134659209)) (node (lf 4362575925) (lf 1008893184392675358) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 1130484879457419272) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 8560226073697495678984) (lf 8121147497) (lf 8121147497))) (node (node (lf 15436529838) (lf 117653516173347) (lf 15436529838) (lf 15436529838)) (node (lf 117111747322053) (lf 7379517380278345973806) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 1130533258372415502) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 9076590795872761413646) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 6493929535256949604372) (lf 548871)) (node (lf 11745452171) (lf 14362894422) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 963865983540903982) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1062934734143586324) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3211591) (lf 8707908120375079010326) (lf 11476770955)) (node (lf 4362477613) (lf 112155421147152) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 891813891691561016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3383707) (lf 9002902921859335503928) (lf 14161207443)) (node (lf 4362543159) (lf 123155772080156) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 1117009263874179150) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 1130538762373087342) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164998020038606860) (lf 963877534721294388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1098963530357309448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 7674584201973245181964) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 7674638249566820237332) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 1144050653250650179) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 936833944711200790) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 3244369) (lf 8707691955289546227748) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 1117015860944044048) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 61028331806791) (lf 123158187999296) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930401964) (lf 1130517868833275972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147990677) (lf 117653516083216) (lf 8560226107782356140102) (lf 12147990677)) (node (lf 16711622837) (lf 7084333437505344225310) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 9371909876321398472788) (lf 65426781003799) (lf 65426781003799)) (node (lf 113039213253971785714155574) (lf 6493992579054663139336) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 14966579343) (lf 1008913531800387648) (lf 14966579343) (lf 14966579343)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1130512367516958732) (lf 14832804045) (lf 14832804045)) (node (lf 1139548160517701820) (lf 8560226075896518934540) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 9002947938064399990804) (lf 13221666949)) (node (lf 130304812884109) (lf 918828887084204048) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035269) (lf 136351522422836) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 891802890870751259) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863667727) (lf 3195235) (lf 9002947946860493013028) (lf 43433863667727)) (node (lf 103916265447589) (lf 94568469331996) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523123217) (lf 1144024264971239496) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 1130533262130511942) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 10469531676) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 6510272585) (lf 139653010145376) (lf 6510272585) (lf 6510272585)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 112155421147171) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 792718756098211854) (lf 15101321431) (lf 15101321431)) (node (lf 8523817025) (lf 6789140487533087719438) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 7305703369191469744150) (lf 13355835527)) (node (lf 12819243183) (lf 1008905279020367888) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 116560447045686) (lf 1679437) (lf 1679437)) (node (lf 136355080093924) (lf 891809493645049904) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 44533509398543) (lf 3195253) (lf 8560172052492199690288) (lf 44533509398543)) (node (lf 11437512784544503578646) (lf 9371810766343270563868) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430150867) (lf 8265096220299510841420) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 1062977065811017832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376969) (lf 94563235029036) (lf 12416376969) (lf 12416376969)) (node (lf 4094074925) (lf 1144001175227056158) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 792718755695558664) (lf 680011) (lf 680011)) (node (lf 8121147449) (lf 9003074032256896827400) (lf 8121147449) (lf 8121147449))) (node (node (lf 3825606693) (lf 136347495546915) (lf 3825606693) (lf 3825606693)) (node (lf 125908377247941) (lf 7379562416274619760686) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1130537656418992142) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 8560117990604973473806) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 8559964871516177481748) (lf 1138821)) (node (lf 26941055131685) (lf 15033172003) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 116559910174766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1098963531162615828) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3342663) (lf 7231916400593078714404) (lf 1155085)) (node (lf 106114751783085) (lf 1117004865827602448) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301325) (lf 963875879145553984) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845590572) (lf 1044936279022436408) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465171) (lf 94562496643088) (lf 9002947957855609290808) (lf 29139004465171)) (node (lf 66524816023605) (lf 136349911810076) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653364884) (lf 1144031961552699470) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 6789032397843495747592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345229) (lf 1116991671687995444) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 698136016963354636) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 6789194529629104635916) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 7674674278363839266836) (lf 4630618117)) (node (lf 97318390292621) (lf 1008892084880637968) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 112162266251316) (lf 7047028805) (lf 7047028805)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933))) (node (node (lf 774704907278172292) (lf 3178841) (lf 7674728330355460833316) (lf 774704907278172292)) (node (lf 64325255864357) (lf 17046683664) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232104501263) (lf 136352327729216) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 1130533261996294212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295670933) (lf 548880) (lf 9003056057440805912656) (lf 14295670933)) (node (lf 499755) (lf 8264925058224903012382) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 138552693194836) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 7231916385199915925512) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843359) (lf 1135012667535679552) (lf 1843359) (lf 1843359)) (node (lf 9371810785588483047582) (lf 9371846803936382615596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832738461) (lf 1130531059214909452) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 6051198666989325418510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 11543085072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747652) (lf 9372062981116543303732) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908967) (lf 936838892849070116) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911367) (lf 3228009) (lf 8781713118765142343716) (lf 96217938911367)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 9298113886230101524552) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 1107994370387132486) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429708439) (lf 819741998096760862) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 7822320294045380313118) (lf 1466539) (lf 1466539)) (node (lf 8120967253) (lf 138555109113976) (lf 8120967253) (lf 8120967253)) (node (lf 9372063017957968232630) (lf 8781532959386884407304) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125356406571173) (lf 1008918479804039244) (lf 125356406571173) (lf 125356406571173)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 882790748645785614) (lf 14967038111) (lf 14967038111)) (node (lf 8389402689) (lf 8560027918612425900046) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1122313) (lf 3375425) (lf 7231952421693516349462) (lf 1122313)) (node (lf 11745452175) (lf 954863182198259728) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 9150593966940080570422) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080077512) (lf 1044931880975925296) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 44533509398537) (lf 3211639) (lf 9076689893756261417008) (lf 44533509398537)) (node (lf 16577405111) (lf 9298059818845317169180) (lf 16577405111) (lf 16577405111)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 1099005862830047336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1515657) (lf 13087637548) (lf 1515657) (lf 1515657)) (node (lf 8389107741) (lf 9150539910550412492830) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 882790748243132424) (lf 1810635) (lf 1810635)) (node (lf 8121131065) (lf 7674485122781442850828) (lf 8121131065) (lf 8121131065))) (node (node (lf 7046897701) (lf 139646433083459) (lf 7046897701) (lf 7046897701)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 792718756500865044) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 7674728318260832927758) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 7231862348601457147924) (lf 1204359)) (node (lf 59926403964941) (lf 1144037463741677664) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528773) (lf 9298167915131978907694) (lf 4899528773) (lf 4899528773)) (node (lf 7047258149) (lf 792718756635082774) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3457357) (lf 8707655926492527198244) (lf 42333143965709)) (node (lf 12886352044) (lf 136347495546896) (lf 12886352044) (lf 12886352044)) (node (lf 130305886822541) (lf 1144019866924728384) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1071957876786708536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645553156114) (lf 105557613084688) (lf 8560181070686570725444) (lf 10182981059645553156114)) (node (lf 106115288719541) (lf 7379472335485979164702) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 16912449614) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 6493893499862860808200) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696838159) (lf 963870381587324982) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9150395803058917769260) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 738675560435449868) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 8560117989505461846028) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 7305793440084505690132) (lf 9463472261)) (node (lf 97318390243469) (lf 918821190502694928) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416009) (lf 12080234548) (lf 5436416009) (lf 5436416009)) (node (lf 15369543845) (lf 1098963531296833558) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 3342681) (lf 7674737337554715590692) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364581849158054887438) (lf 9372081002112122585152) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 140203773485231) (lf 1130537660042870852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 878296495806578716) (lf 9076870070726705397868) (lf 30238650327059)) (node (lf 1007679) (lf 8264952079822667284510) (lf 1007679) (lf 1007679)) (node (lf 999917328870719638) (lf 9298167937122211463254) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775440087) (lf 8707655911099364409352) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 123158188507292) (lf 109964249645128) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575609) (lf 112161729380396) (lf 12953575609) (lf 12953575609)) (node (lf 6510338127) (lf 1098963530625744908) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678910) (lf 8707529813608332689422) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 7231862349700968775702) (lf 4764852231)) (node (lf 61026184060943) (lf 864786790262095888) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747592) (lf 7896107283534492270646) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781959) (lf 1130533259848810532) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988618) (lf 3309933) (lf 7305739412282139934768) (lf 95668115988618)) (node (lf 9002839869819446395028) (lf 8264961085922410414108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 136352864600136) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 1062963871671484496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 9150503881753393463326) (lf 2056363) (lf 2056363)) (node (lf 1549291054145634376) (lf 1130480481410842632) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2039929) (lf 8560181037701221892104) (lf 2039929) (lf 2039929))) (node (node (lf 12282355847) (lf 1135019264605519939) (lf 12282355847) (lf 12282355847)) (node (lf 97926681115943860034904130) (lf 139649520484396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321745) (lf 936833944174329870) (lf 6510321745) (lf 6510321745)) (node (lf 3195139) (lf 7231916388498450808846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9076626829067826954262) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 12885426192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 138550679928886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 1071953478740197424) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750792) (lf 3342711) (lf 9076861030542101807152) (lf 10035389090457605750792)) (node (lf 135801968418967) (lf 112160655638556) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433477) (lf 9371954907919625748556) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 1071986464089030764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 253979) (lf 864786790463569966) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019)) (node (lf 8121032761) (lf 6493920523659648335884) (lf 8121032761) (lf 8121032761))) (node (node (lf 7046832137) (lf 963886881576763476) (lf 7046832137) (lf 7046832137)) (node (lf 47834058006599) (lf 9371810776238875213870) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 882790749048438804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 7674737325460087685134) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 9076842997451894620174) (lf 155653)) (node (lf 11745468587) (lf 1135023662652096579) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 9371846805035894243374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1130517865612050452) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3293509) (lf 7674737329858134196246) (lf 1006739467)) (node (lf 4362477615) (lf 954873077803057168) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 7822338327135587500096) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 1130538758212337712) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3416479) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 35737953558581) (lf 116558702215196) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 9372081008709192351820) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130538762238869612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 1144009971319988270) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 138549069316126) (lf 16980091037) (lf 16980091037)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667)) (node (lf 136905708437736) (lf 6493992581253686394892) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 873778601320824964) (lf 3326231) (lf 6789194534027151147028) (lf 873778601320824964)) (node (lf 59926403915789) (lf 17046683715) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3539279) (lf 7305739405685070168100) (lf 95118293049483)) (node (lf 16308936883) (lf 14362001424) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 8265105220901695832128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 891820486613844036) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295408787) (lf 5235040272) (lf 9003056050843736145988) (lf 14295408787)) (node (lf 16711622839) (lf 9150359766565317345310) (lf 16711622839) (lf 16711622839)) (node (lf 7986667591) (lf 117661971955796) (lf 7986667591) (lf 7986667591)) (node (lf 113039213253971786519593046) (lf 8559928836122088685576) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 86441664369572064459407374) (lf 954868679756505152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 7896071249239915102252) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 882790748511567884) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 7674728317161321299980) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 8560181044298291658772) (lf 11074117765)) (node (lf 103915460010125) (lf 783720896249823248) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 123157382692916) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 1130500274499485732) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789811215) (lf 3318163) (lf 8560226089090658467876) (lf 43432789811215)) (node (lf 99517816152213) (lf 774704903049543708) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 963880277192065096) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663150) (lf 1044943975603830854) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10256777044238822162438) (lf 107212853329948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 9371765731446508404766) (lf 1548459) (lf 1548459)) (node (lf 6510272597) (lf 9372062999808240975958) (lf 6510272597) (lf 6510272597)) (node (lf 135805995245751) (lf 7674674271766769500168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3557138469) (lf 13423370312) (lf 3557138469) (lf 3557138469)) (node (lf 869299194305118384) (lf 7896161321232462676012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604047) (lf 698140415144149006) (lf 8523604047) (lf 8523604047)) (node (lf 8523849825) (lf 8781325797102559870990) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 9076536757075279380502) (lf 13355786375)) (node (lf 11142328850567662002190) (lf 1144009971319816208) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 15772262603) (lf 963870381587415094) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 1130504673351368752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 3309935) (lf 9076626843361478115376) (lf 44531361898509)) (node (lf 11437260579666835947542) (lf 105563585773596) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 5839167571) (lf 13690847308) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 1130537660848177232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376981) (lf 1144001175226966046) (lf 12416376981) (lf 12416376981)) (node (lf 4362575917) (lf 10603839518) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 698140414741495816) (lf 761931) (lf 761931)) (node (lf 991351) (lf 8707800026287440527368) (lf 991351) (lf 991351))) (node (node (lf 15436464262) (lf 117653516173379) (lf 15436464262) (lf 15436464262)) (node (lf 125907840344261) (lf 7896026214343152943150) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095056) (lf 1071941932995690510) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 7231952417295469838350) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3375377) (lf 7231799298206673846292) (lf 286739)) (node (lf 15772016811) (lf 1117010363385823299) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 1008901980485697582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130533258775068692) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3227975) (lf 9076843001849941131286) (lf 13624254603)) (node (lf 3288702993) (lf 954875276826345488) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 9150503900445091135552) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 1130512370469748792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161436819) (lf 3473791) (lf 9076689898154307928120) (lf 14161436819)) (node (lf 66524816023607) (lf 9150593952646429409308) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470204565) (lf 1008923970718318670) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 1130538762775740532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663780156267462668) (lf 1008913530995081268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1130537656016338952) (lf 1810525) (lf 1810525)) (node (lf 136905708339384) (lf 8560027917512914272268) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 8560081965106489327636) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 1144052852273938499) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 105565196386356) (lf 5436416069) (lf 5436416069)) (node (lf 15638241477) (lf 936831194120192022) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 3375445) (lf 9002839860469435924516) (lf 112710479093893)) (node (lf 1482805) (lf 1144037459110920208) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 9150593972437638709312) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298226494919463764140) (lf 1044942876092203076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295474325) (lf 123151745310736) (lf 9076734941847163109446) (lf 14295474325)) (node (lf 16711688377) (lf 7379481342685233922078) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 123159530176596) (lf 65426780905495) (lf 65426780905495)) (node (lf 113039213249465437307715638) (lf 7674584199774221926408) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 936833944040112140) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 9002947933666353479692) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 94563234840592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 138550545711156) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 891802896575283236) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370651179753903570950) (lf 3309923) (lf 9076734923155465437220) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 9150359765465805717532) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412305) (lf 7896161336625625464904) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 1071965573368102982) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 105563719991326) (lf 1564843) (lf 1564843)) (node (lf 8120967255) (lf 9298276029010826690656) (lf 8120967255) (lf 8120967255)) (node (lf 135805189939383) (lf 7674728314962298044424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 112155421147203) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 792711607997562894) (lf 17114603743) (lf 17114603743)) (node (lf 8523620417) (lf 7231862345302922264590) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1237127) (lf 3391803) (lf 7674638250666331865110) (lf 1237127)) (node (lf 11879702671) (lf 12080021520) (lf 11879702671) (lf 11879702671)) (node (lf 44535388921925) (lf 117659958689846) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541542600) (lf 1130512369932877872) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175837705) (lf 3277173) (lf 8781532981377116962864) (lf 26939175837705)) (node (lf 12416639155) (lf 7527172387765978988572) (lf 12416639155) (lf 12416639155)) (node (lf 16309199059) (lf 116561923440716) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187076642734132) (lf 1130533264412213352) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220745) (lf 963864884028997667) (lf 1220745) (lf 1220745)) (node (lf 4094074909) (lf 7896161313535881281566) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 1130500272620437512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 991349) (lf 9076861008551869251592) (lf 991349) (lf 991349))) (node (node (lf 3288637449) (lf 136347495546947) (lf 3288637449) (lf 3288637449)) (node (lf 117111747289221) (lf 864786791201767470) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1107970730014720014) (lf 827459) (lf 827459)) (node (lf 3482023) (lf 9002839848374808018958) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 8707538824106122330132) (lf 1204357)) (node (lf 26941055131661) (lf 15033172035) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035945575395639430) (lf 117659421818926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437))) (node (node (lf 42332338626571) (lf 3162443) (lf 7305703376888051138596) (lf 42332338626571)) (node (lf 11879694508) (lf 116553870327824) (lf 11879694508) (lf 11879694508)) (node (lf 130306155323533) (lf 1008911876090347584) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 1130531062167699512) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 107213926793232) (lf 9003074058645175894072) (lf 46731190509587)) (node (lf 8120639541) (lf 138548935098396) (lf 8120639541) (lf 8120639541)) (node (lf 1098995421161226388) (lf 15033172046) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 7674476113383164837896) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914386137229) (lf 864791188510081078) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 7896017206044386557996) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 1130481581190922252) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 7674638245168773726220) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 8560117993903508357140) (lf 2483200005)) (node (lf 95119232770189) (lf 10469212176) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 9150503893848021368884) (lf 4899512329) (lf 4899512329)) (node (lf 15906676901) (lf 1062934734277804054) (lf 15906676901) (lf 15906676901))) (node (node (lf 918820095354028164) (lf 3211609) (lf 8560172045895129923620) (lf 918820095354028164)) (node (lf 64325255864341) (lf 1144050653250650128) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 138551351017536) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538450182190) (lf 1071964473856475204) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117110136348821) (lf 1597456) (lf 9003074071839315427408) (lf 117110136348821)) (node (lf 1007677) (lf 95668115193886) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 139652204838996) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672231) (lf 7305703361494888349704) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581213) (lf 1144019866924638272) (lf 1581213) (lf 1581213)) (node (lf 1581121) (lf 918828887218683948) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 1062934733606715404) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388959) (lf 6493920524759159963662) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 1116987273641295888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 8265006136212335362102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577847527) (lf 1130517866685792292) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3309929) (lf 9003074047650059616292) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 98966515908636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 117661166649416) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 1130538759688732742) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 954849988058832926) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 109961766567966) (lf 1466523) (lf 1466523)) (node (lf 8120868937) (lf 139654620758136) (lf 8120868937) (lf 8120868937)) (node (lf 9150697582724241866934) (lf 9002893888271801679880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125355869642884) (lf 13690830915) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 1130511268139532302) (lf 17114587295) (lf 17114587295)) (node (lf 8120967233) (lf 8781388847497343172622) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1140924423) (lf 3408193) (lf 7305739397988488773654) (lf 1140924423)) (node (lf 16040452267) (lf 12214255632) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 9298167919530025418806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1130531061630828592) (lf 1925227) (lf 1925227))) (node (node (lf 10035244958226898321416) (lf 3252619) (lf 8560226095687728234544) (lf 10035244958226898321416)) (node (lf 135802102669463) (lf 918820091125661724) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 117661435084876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165137297544) (lf 1116987273641484332) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559221) (lf 9371900839435329765406) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 991337) (lf 8559928838321111941132) (lf 991337) (lf 991337))) (node (node (lf 7046733833) (lf 139651063988302) (lf 7046733833) (lf 7046733833)) (node (lf 8412670170696942895236) (lf 105564793733166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843843) (lf 1130500273425743892) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 8560172033800502018062) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 7305649324896429572116) (lf 1597575)) (node (lf 26941055082509) (lf 16643981379) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 9371954891426951331886) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130500273559961622) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3539277) (lf 8781442902787499622436) (lf 42334217707533)) (node (lf 1466419) (lf 139646433083408) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7896161332227578953792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1130534360702631992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645083369476) (lf 109955994902544) (lf 8781541999571487998020) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 5839151175) (lf 17046683726) (lf 5839151175) (lf 5839151175)) (node (lf 66528440148023) (lf 6789041405042750504968) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551816850382935736334) (lf 12214362166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 7527091331768779194412) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 792718755963994124) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 130304007577765) (lf 954849988058529808) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 1116991671688085556) (lf 7047028745) (lf 7047028745)) (node (lf 9003074085041038983332) (lf 1130537656955863062) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828892453707908) (lf 3359067) (lf 8560181053094384680996) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465358) (lf 7822338331533634011208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 1107993270875504708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371475) (lf 864776894858919964) (lf 9076897092324469669996) (lf 47830836371475)) (node (lf 417835) (lf 98966650126366) (lf 417835) (lf 417835)) (node (lf 1108007568553951382) (lf 136353804124246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440055) (lf 9002803816279254106120) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 954873077803057187) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 9150503889449974857772) (lf 12953575601) (lf 12953575601)) (node (lf 8523620447) (lf 1130537656284774412) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443547838) (lf 6051207674188580175886) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 7305649325995941199894) (lf 4764917767)) (node (lf 11142112670088899674126) (lf 954858784151683088) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1044949476249731208) (lf 109963377180726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023655) (lf 1071946881670430756) (lf 2023655) (lf 2023655))) (node (node (lf 95668115988614) (lf 3162479) (lf 7674674293757002055728) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 100066027552796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027423944) (lf 138551887888456) (lf 14027423944) (lf 14027423944)) (node (lf 2007157) (lf 1130533262801600592) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 10603749406) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 9371864810638310735902) (lf 2056347) (lf 2056347)) (node (lf 1549304248285167688) (lf 698136016694919176) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147509) (lf 8781541966586139164680) (lf 8121147509) (lf 8121147509))) (node (node (lf 15503646895) (lf 1144026463994478659) (lf 15503646895) (lf 15503646895)) (node (lf 97926090784102505085681668) (lf 7379508373079091216430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794717) (lf 1130517865209397262) (lf 794717) (lf 794717)) (node (lf 3219847) (lf 7674638246268285353998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490004103) (lf 3178821) (lf 7305793441184017317910) (lf 13490004103)) (node (lf 1450033) (lf 1116998268757737488) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 139650191573046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1130534360165761072) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605734408) (lf 3449251) (lf 7305793459875714990136) (lf 10035389090457605734408)) (node (lf 16577454263) (lf 9150503880653881835548) (lf 16577454263) (lf 16577454263)) (node (lf 5704818709) (lf 136353133035596) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028021) (lf 1130534364192292972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286299) (lf 95662746656814) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 9150593953745941037086) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 6789068428839538032652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046897673) (lf 14227767363) (lf 7046897673) (lf 7046897673)) (node (lf 56630687948871) (lf 7822320302841473335342) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 1130511268542185492) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 8560181040999756775438) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 9076861011850404134926) (lf 286725)) (node (lf 11611234443) (lf 1135023667417153620) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 112161863598126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1044920335634071572) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3342661) (lf 8560181045397803286550) (lf 5033287691)) (node (lf 3288719377) (lf 1008916274136809488) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323595) (lf 7896125303430559924288) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 882806692436803640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 3539325) (lf 8560181064089500958776) (lf 14161191059)) (node (lf 3825655861) (lf 8265105201110486532124) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 963886874261880910) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1130537662861443182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478020865789331144716) (lf 107214463942708) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9298023808193998979228) (lf 139648580960286) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933496) (lf 6789140486433576091660) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1089541) (lf 3375389) (lf 7231916391796985692180) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 17047249022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 100067638165556) (lf 7047028807) (lf 7047028807)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3178833) (lf 7674674287159932289060) (lf 112710479093899)) (node (lf 12282388627) (lf 1117010363385823248) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 117660629778496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 1130512371275055172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 13086867472) (lf 9003074065242245660740) (lf 117110136283283)) (node (lf 12953526453) (lf 9297933719155262193694) (lf 12953526453) (lf 12953526453)) (node (lf 5839052823) (lf 9150548947436481200212) (lf 5839052823) (lf 5839052823)) (node (lf 113039213253971786519461942) (lf 8559955857719852957704) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10671546511) (lf 954870336271843392) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 1130511268005314572) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 8560172032700990390284) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 8560226080294565445652) (lf 13221601413)) (node (lf 130304812884133) (lf 864785690750451728) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 9298167918430513791028) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 43433863553039) (lf 3514795) (lf 8707800041680603316260) (lf 43433863553039)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523155985) (lf 13422411848) (lf 44535523155985) (lf 44535523155985)) (node (lf 139654017630382) (lf 1130531063107223622) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10256777044239291965446) (lf 963856087935901724) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 864777995108745246) (lf 1548443) (lf 1548443)) (node (lf 5839167561) (lf 136354475212896) (lf 5839167561) (lf 5839167561)) (node (lf 140204310323415) (lf 8707691939896383438856) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3557072901) (lf 1135017065582231619) (lf 3557072901) (lf 3557072901)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 1130485979371716622) (lf 6375989279) (lf 6375989279)) (node (lf 8523849793) (lf 9076473702282449567758) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 6789194535126662774806) (lf 10134610055)) (node (lf 11879702699) (lf 900818886352863248) (lf 11879702699) (lf 11879702699)) (node (lf 13758980235) (lf 1008906378532208694) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 882802294390292528) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854089) (lf 3342703) (lf 7305793455477668479024) (lf 26939175854089)) (node (lf 11437512784544570728498) (lf 9150449837458353291292) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 7718232147) (lf 1117004865827618892) (lf 7718232147) (lf 7718232147)) (node (lf 112434676557187077582389332) (lf 1107999867945271376) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237129) (lf 1144021518340046878) (lf 1237129) (lf 1237129)) (node (lf 4362575901) (lf 1116979577060179998) (lf 4362575901) (lf 4362575901)) (node (lf 1007709) (lf 1130485978969063432) (lf 1007709) (lf 1007709)) (node (lf 8121147497) (lf 9076734907762302648328) (lf 8121147497) (lf 8121147497))) (node (node (lf 15436529798) (lf 639043) (lf 15436529798) (lf 15436529798)) (node (lf 112713432342661) (lf 8264961095818015064110) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 7305739393590442262542) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 7305586274501646270484) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 1144031961552699427) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 963880284776317062) (lf 11677581358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3260743) (lf 9076861016248450646038) (lf 13624270987)) (node (lf 35737416605713) (lf 1008918473160097808) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 9371864829330008408128) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 936849887965347896) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 8560226100085774745656) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 9298167905236374257692) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269653364932) (lf 14362001486) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 5239505895649074839560) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10537312397) (lf 12080144436) (lf 10537312397) (lf 10537312397)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1107970729612066824) (lf 6510321749) (lf 6510321749)) (node (lf 136905574121656) (lf 8781388846397831544844) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 9002803822876323872788) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 900805692213133328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 7527172400960118521908) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1130517865746268182) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3539285) (lf 9076626836764408348708) (lf 112711552835717)) (node (lf 29140480991253) (lf 16643981328) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232238784527) (lf 9298167925027583557696) (lf 52232238784527) (lf 52232238784527)) (node (lf 1135037413527748780) (lf 1130531062973005892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147925125) (lf 123158389325840) (lf 9076843028238220197958) (lf 12147925125)) (node (lf 1116998273120780468) (lf 7822203200455068467230) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038389123694614) (lf 9371954912317672259668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204444672243) (lf 8707601867903835865096) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302685) (lf 13087801408) (lf 1302685) (lf 1302685)) (node (lf 17114325167) (lf 7896107278036934131756) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 1130517865075179532) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 9076861010750892507148) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 8781695095570539806740) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 963864884028997648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 139650057355316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 891802894427799588) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723237347941498886) (lf 3178857) (lf 8707908128071660404772) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 1130534361642156102) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 1134992876326379548) (lf 10671546503) (lf 10671546503)) (node (lf 1564827) (lf 9150449838557864919070) (lf 1564827) (lf 1564827)) (node (lf 8120885321) (lf 9372063005305799114848) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957968363734) (lf 8560172030501967134728) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 125905692565637) (lf 954875276826345507) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 1130500273023090702) (lf 15101321375) (lf 15101321375)) (node (lf 8389599329) (lf 7305649321597894688782) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 8560081966206000955414) (lf 13355901063)) (node (lf 16040468655) (lf 1116991671687872528) (lf 16040468655) (lf 16040468655)) (node (lf 59928551710789) (lf 9371909859828724056118) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129425608) (lf 936845489918836784) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361882121) (lf 3309941) (lf 7674737344151785357360) (lf 44531361882121)) (node (lf 12819308727) (lf 7822320292945868685340) (lf 12819308727) (lf 12819308727)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028083) (lf 1071984265065775208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515669) (lf 963877534184423468) (lf 1515669) (lf 1515669)) (node (lf 8389107765) (lf 8265096195010743402526) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 828747552714588168) (lf 1827037) (lf 1827037)) (node (lf 8121131113) (lf 6051171644292049518604) (lf 8121131113) (lf 8121131113))) (node (node (lf 7046832165) (lf 138546787237955) (lf 7046832165) (lf 7046832165)) (node (lf 8412670172896167502018) (lf 7822284274044454305838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 698140415546802196) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 9076626824669780443150) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 6493992585651732906004) (lf 1597573)) (node (lf 24741897609229) (lf 15033983072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1107970730417373204) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888523) (lf 3375437) (lf 7674638258362913259556) (lf 24740957888523)) (node (lf 105564995961004) (lf 117653516173328) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 12885540928) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1062950677531951160) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 95662008287248) (lf 9076861034940148318264) (lf 46732801187861)) (node (lf 8120705081) (lf 139648446742556) (lf 8120705081) (lf 8120705081)) (node (lf 9003002017000365523092) (lf 1117015860944044110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 8559919828922833928200) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 100060793167926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 8264952087519248678956) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 698139315498287116) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 7231952416195958210572) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 8707691946493453205524) (lf 4630683653)) (node (lf 130303739125925) (lf 1116978477548142608) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 963869282075787316) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130533258909286422) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3277145) (lf 8707745998485074772004) (lf 918828891447050372)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 139650862661696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 1130534361507938372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 138546787147792) (lf 9076861048134287851600) (lf 7822230220957683957892)) (node (lf 516147) (lf 9150368773764572102686) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 9298276022413756923988) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672215) (lf 7674638242969750470664) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843357) (lf 918844280247222307) (lf 1843357) (lf 1843357)) (node (lf 4362543153) (lf 7822338316140471222316) (lf 4362543153) (lf 4362543153)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 6789068429939049660430) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 6493992586751244533782) (lf 4764803079)) (node (lf 8707709976289488437388) (lf 1135001672419213328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560226109437932765320) (lf 105565330604086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1044925283906158628) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 3195245) (lf 9076861023945032040484) (lf 86871016292486)) (node (lf 9002857885867424759972) (lf 9150395794262824747036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396576851988690042896) (lf 123158724870216) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880243) (lf 1044949473161969744) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 963857187447529502) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 918821190637289502) (lf 2056371) (lf 2056371)) (node (lf 8120967241) (lf 139654889193596) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957162926262) (lf 9076680864566774104072) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125356406513796) (lf 13691805772) (lf 125356406513796) (lf 125356406513796)) (node (lf 1613893) (lf 136350985551916) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 891797947900542990) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 9076536752677232869390) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1140924421) (lf 3440961) (lf 7674674279463350894614) (lf 1140924421)) (node (lf 16040583343) (lf 1116992771199516688) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162573) (lf 9371954895824997842998) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1062946279485440048) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3277175) (lf 9076734929752535203888) (lf 10035389073414974177288)) (node (lf 12282388631) (lf 7822338307344378200092) (lf 12282388631) (lf 12282388631)) (node (lf 1744981) (lf 123158993305676) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1108013062084804712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 1135001672419401772) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 8121032761) (lf 9076437672385918910476) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825606665) (lf 963886874261880867) (lf 3825606665) (lf 3825606665)) (node (lf 8412670172895966150788) (lf 9150449847353957941294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843811) (lf 828747553519894548) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 8781532962685419290638) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 7674584206371291693076) (lf 1204363)) (node (lf 59926672416805) (lf 16644595832) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 136351119769646) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 828747553654112278) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3359055) (lf 9002803831672416895012) (lf 42334217805837)) (node (lf 3691421747) (lf 1008922871206674448) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 8265096213702441074752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130537659237564472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645553156100) (lf 109964249595920) (lf 8560226106682844512324) (lf 10182981059645553156100)) (node (lf 136901614297269) (lf 7895981169550786134046) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986667603) (lf 1135043453861691470) (lf 7986667603) (lf 7986667603)) (node (lf 69826975260727) (lf 7231763262812585050120) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960965571011592206) (lf 918839882200670272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 828739301008433164) (lf 6241755165) (lf 6241755165)) (node (lf 8389566573) (lf 8781478918390379118604) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 8560172037099036901396) (lf 11074084997)) (node (lf 103915728511117) (lf 10603446288) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 116560312827956) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1107970730551590934) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3391835) (lf 8707755005684329529380) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 9371657643955939688476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644900102929432590) (lf 7896125307828606435400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654017663206) (lf 1130538759554515012) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832447049751) (lf 918820090991370268) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 7896026205547059920926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108003719927611542) (lf 138552827412566) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775308983) (lf 9076590792574226530312) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 106115557171377) (lf 9371864818334892130348) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338079) (lf 1107970729880502284) (lf 6510338079) (lf 6510338079)) (node (lf 1148555359906676926) (lf 6789077437138304417806) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 7674584207470803320854) (lf 9597689991)) (node (lf 11142328850567662002218) (lf 963865983540641808) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1663051) (lf 9298059833138968330294) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 1098968479434702884) (lf 1892551) (lf 1892551))) (node (node (lf 783713206178758790) (lf 3244399) (lf 8560118009296671146032) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 7822284264148849655836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034097868) (lf 139651399532616) (lf 15034097868) (lf 15034097868)) (node (lf 68727597867123) (lf 1071971070926241872) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7896026205551422750854) (lf 13087522846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 954849988058923038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1549304248956272712) (lf 1130481580922486792) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528440393833) (lf 9002902895471056437256) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15503581319) (lf 116553870327875) (lf 15503581319) (lf 15503581319)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794705) (lf 1044920335231418382) (lf 794705) (lf 794705)) (node (lf 3260675) (lf 8560081961807954444302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13490004101) (lf 3195205) (lf 8560172038198548529174) (lf 13490004101)) (node (lf 3288719405) (lf 1144019866924613648) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 109964048269376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 1098975076504469552) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3187075) (lf 7674728341350577111096) (lf 1204243)) (node (lf 16577388695) (lf 1008892084881047580) (lf 16577388695) (lf 16577388695)) (node (lf 7852433429) (lf 138552156323916) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 1099008061853302892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302683) (lf 11677491246) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 9298167906335885885470) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 136905775554745) (lf 8707529812508821061644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1333122668064800776) (lf 14228676692) (lf 1333122668064800776) (lf 1333122668064800776)) (node (lf 47834057990151) (lf 7896107279136445759534) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 891797948303196180) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8781541969884674048014) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p38425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79a954c16f203d489e27d84ff2166489c80f52a7902620d2952d0b308821042919d23310fd4a8e0ca81368e57157c3e687278e5617cc39352a18ca20f4439f877d0826432c22090b3253f00bc93e529d831e04da94dc62b0e214a66949826d219212d47e852978ca6479a94ac3c90c961494203529384de4772948c04b02e94a36946928f80c63cb2946c07900e242ec32283c900da417c0288527080e224446288d50eea198a945c16f214d4a2611f823306bd4a1e8be888aa50b15ec24e52838022006430a90c70c32090c859849b016d4a0690e88cea4ff12d4864527d878e188c914c4fb07c115061e88443245114fe29f85790a8149ee03891a4a4f313ac29e52778d9e18dc308527582da407a939c4fd07c149ae934926b02891b161e786c4a4e3063c923526f805a00a47c5526d8792101c0a0926b85be223a934c64b0a5a101a3fec8c50ff9499e32d80650825499631587830cdd1b263de86c8a4c723d4405440d87a2103216fc8e310450b6e16f834305b522c603888b0a4c304b42d78512a4bf17ec39288cb120223ca92ec44b24b718b433452598aea15bc1d587bc8e2b1ce440e470f808a0742357c7150c021c3a355c6af0bfe1aaa3dfc34906821efa92bc4db0b4a129a428c8e910a1495610182628a0f141c2c552538d9e1c32928c6cf0c6e1c32899d2512266494488751338ee644ca40ac81508fe21ec44e4af9813a2be2928c77b0ede444a927c08901a9493604480b68eaf1b3c38847538ea6181c3ab524b8cba07a2241c3a10905219e47e8866a4931d443a782ff0a75491e04480b4a48b060c0be80b4a48713b436d5241911648fe48088eaa47b022406b523b840e009291cc3c9080923b647188eca46f0a841af52358cb21842919c9010fed48c690e88a6a45f222447f87f4a3b3006c8ec522d8ebe3ba2915c4ad150548a602083f48dab18443cc86d50b15489e02583f4a44b193433552239a72488655284cd1a1d45ee0de917b0391487e1e383de88030f24200521d91fe222290dc5770b12127a368c7990da148661e38619085e0f7a368c6d10b15485e38487a8a42b11842c8847ca427054c2e981ac817b17541d887be817302e400980bca423134c07c520f8b560f8c24f520d8f2e17443a587bca41705ec1cc80cb034548263cb872f0f79481e38286f50c211eae3cb83a50b9a1ef432a83790b4e1eac33e91f6a40b17349004483840a0a4c13d447f88fe159424152038f2a16b437d87aca4031e5c1d287bea3ff1fac41b51fd9a8e1f0c6a551fb9956352c3e38d48a3f316c43d551f78f2a1ea43d586cf0c6218428fac03f23e718e48f8c2cf03ad1f7600787dd0fb514de0378536a3771e5c39787bd0af21b6a005c00b000246ea29bc3d10a6e196c20a51ef875e1f028f6c62d07dd47ae317866ca3d346dc3fd51e785e2079a8f2c3250f1920761d587ba8fcb1f9440e46b58f621ad2284c4450ce1141628285090b15478e2eb81baa3c3194c0f351df8cba1e328eec65303c9476e315866aa3b3007c06b51d785520d7a8eac5ab0945474e381878aa3a30f44222865108251f863f088b70ab92bf652a8afd013a2b323e0c7970f81473e1e7804d00494736275858aa397110442344978c66125c1fb5171801200048b848199202206246ec8ff11b923be3f288ee9bcb379c6f2858aa39318ec02683f2a38f23144425171823a45c42ae483f920220fa8e2c51b0ab9470e0d380daa3831114423c65123651fa63f48846a37f060c04851bd84d6099c1af51bb8aba45cc1f051b98136027456551b791c622da8dac08f01ad103e1e8840ea3670f4420851a587a246928d8c7c517b146be1d083c4a35b12e48d5c7ed107146a63cb87bea34f1e5c0f486590cba1f028d2c65f0821468e32e81e6a34304940988024a33f081413d519d8b5614428cdc65b23330f4420a5197836a2aea8cac3d10cbe10528c9c65f03d146462d284db093d463e1bb83c4a31b2204402c8f51009227e485889ea317220c40dc8e31035236647a88d8a3131b3c38551879a921a8c5e751858b4a127a8c1d1730ab545c68b88818a303169c1bf917f8f2a1eaa8bec90110fd22c632f81e69147236447a88808fdb1fb4451484d920a21323f9c7f3113e12fa3f5c7eb116145ee44288c5108945e62d884a4a2ef0ddc8b251758aba45ce43f9171920222d28b7c86311fa20aa3ddc7970f7545b643f890111a145ae0bf818301ad45a633e86a68ce7193c33446718ce217f433951678bfa17fc35f5165840a094a8b1ca89051e2ec28b0ca89198e03145aa515f88ce162a8aec2911511456e3ca83830d461eb28acc05f0102004c06b46c787161b1a8abc7ed102203e2414c8751027241441447ef8fde204a8aac37b049921864828860a2a70f4c1ea858a923f247c012515185422f8a579c36906ce2bca5f1c20506f60d7a464c1790b42062242ec38d07162f8a363c29f05d11b1631b83f481bb1b1430286c681b7036c00c80dc8fe31fc442e47d98fb223242fd514f921a2166474885890ab242c42a4103820600928a6c4eb0a25240e4828902a297017c06b514990e620ce48588329077231c41d4909921624228a3c5fb119e23fc46451458fde20ba8a1c1790132062c8a0c0f9177b20a4482880e94ab45045de809b14a9450604c809f152544fe67e84c51a31) (ReplayFast.packedGroup 6 0x429c85d826b20be4b7c293805d089e42cc9709274a5bf0b848f0426b84d601740408041007a42cc80f92df0eb6149c32981e705c24b2a96fc081007a407c02090b300ba0f2429392dea5c31de496552df8ca6079c33782e10c26022a28cc3d10ca2112420845158a2a15c428c52cd89fa00dc2ae88b511722404462887f11f20f842f58728a597040427e81450aba4aae412887111754aa639f853ea53b4a1c93e48f1879e0fd2470d2390d6b033c931888c87bf17fc36142f780760202135c16720bd022e01b84fd02020f840a2887d00ef23fc40f4075a18a022c1ef865100ee184c03a86b50f06432c31192d7216501d696690a70d6a1d6c1ef80771caa394c03a81f7212e4b2c8ee88b104d6238417b905e91c30b8486685eb0bce04e429483010e520a8415388f111f623fc43888b3104a15740a284f70202407c021929c8d6b0f7c03b86510c2619aa1efc3df0eb642ec02b86b50f021e0c86688e121951ad696690a707be42ec02b81f70d6a425a938c3cf008e4b7a8e2c4b50d6d2396170814487bf42ec1ef909700ae23921efc05703ee039c07690a71fa23e2c32991e703ce417c17992e1219901de1ef807700ea471485d8651255547163c090cd0f06432c3ad88e1a52a1494393c88911fe22cc2ae84ff255101de72a8e53214e07dc84b865325ca47740f38f8b04d601dc17bc2f724e246f203bd0a703ee425c94990c907be4b947c592a51fa201d403b86b521764b2c86686470ca6079c8ee826b07a20b8412c875b20be0c0429482a9238a432c31586110f6219d439388f711f6238c43888e1104a1ae40628146a38b1b3439488f311e2240447f887f1166471235ac65303ce0b8494990c923ba099c135875b0d6a224446288f925d6433429292c0a5d7395472982f925a649c69449270a5831ec439351c5a38a49f496052e99fa203847c552e790fe13f448088b50ac10f7e1ef92cda5ca3e2a94dc6770d2935163b28d44a533149c20348858cd619c43168454882b04040a243df80ee01d472a8e530ca607940f383a7082a425c94982672192239492d90b325ce0f7c17b929906bd0f7e8668647078e0b8472a8e5320be14a494d82ed06be08fc0c880b908d60f7c3b287b1110a4b34393529ba0be433429482e1214e0c043b582a105524ba4442887f118a240447c88b50e521574366929aa5d30f1c93e83e12537432c27b929aa5cf194c0f2826703ce395472992d3253308fc938c3c10535239694990c90ca6079412c90bb25764a6435a864911ca431a20ac65303ce0b8403a81f701ce429c7e891e705e6022482f90cd25c242ec1e884150a5221f447f881f028a03fc080927100494b8632981e705c24b84296888f11c6208c0a3819924794b9607680e1212e3f44952c26d23b9105632883d1082a4a92971c60900494b861e4926920be069c91e52df89360fca950c499091a162a298c5310b1549c6021901e882b00bc1e380ed1f160f7c1f0846b09fa105480f46b5a5264a6486486492471105602180e724e23f42202c18f008602d20d5c1ab01ad022e862808b25be4a842028415218d101695092df0c3a432c3c190a70ca61ad420290baa5434b7c3be92a12196187486352df8c264b76329866aa5b71afc96cc72f0c214b5602b9294a5a70be417e835e8117431404592d32542105620a92d5214d4b5e220866ca5ab1e0c86590cd0ca6079c8f382e120be4ae485d83d1254a4b1602a92c4a573192c95c4415a54243343ad862903ee425c32981e703ca4a4c170826d219219b47e88053080a42ec1e88441216600bc03d87ff10e223ec3d887270a361052950c6290c9e1e0485384052176079c17f92a120be19b443f80550882240485987f7005e01ea969c08b0ca64aea968c3c305314b3e48088cb0bf51cb632583c924d214b4448872d259b231447c52bb8c5219aa914c64f0cd523be477888491cf23fc478408ba4524aec96590cd0ca20f4486381e703ca0b841d386b5214e479c176905f0a52022c95246b58ca2079412c90cd03ee425c949826d21923f4402986b5239642ca35ac6470cee00bc03d87ff10e2239c35a52cb8ca24b1e1e881e70e7e105295dd2292576433492d90b30ca20f4486381e703ca4b1c17083a7214e479c176905f0a52022a964c7f700f54aee32892bb03cd496e328844124b5022e02a8e551ca60f1c017807b0fee1fd448088ff10fe207c93e83df07c20514865847909ee13f407f8f8b203e010c1688025026e022c0ca835ea58f43340f381f70ed6425c94990c9219a20743d88ab4a5770bfc82f8055257618b431590b321964b16017927d258748cc03d52bb8ca219aa202c057079207dc84b81e52526096494c826d21923f4432484051112223447f88f50fea202c03d8003019d239633b88e4a45342ec86392292576429a960c62d21654ae602b83c90a4e4ae420352bf81120362119c043031e022c11980b2a57b180433552bb80ae0f2432991e703ce417c17082f3219a49a429692b99112223c47f88e30fea208c03d800502894ade00f80baa45342ec02b83c903ee425c32981e525264a6412c90c90cee192420288e59122231447286b6a38b19448e2844121660f1c0179228a38b0f4420991c5244f13dc91352b58cfa1aa2959c2f303cd4ac61e3802f07c14abe33e86c2a55b193436152ab864a)) (q (ReplayFast.packedGroup 6 0x499a921c42925a9484e3cc92428f7f17343df520d82fe484a8fcc79523f1482e2e3920a892f0f3c24b51ed879e47b28f3c06d23cd472632991ea821f060408746db8f321b6a3dcc7970f711ef63cb87bc832f05f40cb43f1879e0fc21fbc3cf07ed1a1e3cd86868f531e543d447a78f2a1e9a3d2c7950f49104e1e8841289eb0f5427a41ad82fe06b23d6c7950f590fce1e783f287df0f3c1f7480b80da202a8c9c06d252d456e03492a4a1770eac90640bd8f2e02f2853c0712325425e1e791c8a0bf16c48ad4fd189220fca444c0250c12079203ac4eb0a71000e001816700e921fe0a4802484af17a435b407580ea2224853800320be095c02c8fd100ba42ec32f90970fb7018c13681e488230b8445842579112000c03187db10fe197c208425184a20d1412b526b8e7e1e2a8d2d27d219b45cc2b050c9886649ca859c65b236521fe00187db00ca197c8d990cd0fb6000c8538443216601d430c87db0cbe000c03281e504de4324320877b0cc62344480887f218e49d28a8c0652365433603a90a7212f07e484b50c7806e49ca862c6572365407e03291a49e5b4a1c91c4e538c6649c2463c3a722a120be417833f118e21ba47dc06318bd1f6e001816d0fb622260b98002904717448f747dba17601d48538427203e19141e4800300c6222482f81010a4e1f6c20390cd111e19744718823082a0b840f3488982ce000a048c467079e0774137826704da1844048849b0d0d221632a867d0c2120961e786cf24ee1aec3ac480b85fe468a3edc3c911090fd63ee888a800701d479681fd214e000c02b8e532175059622e91b281834aac0a240038fb63cb403a81fd214e000c0388c5f219a1d9c640905f0a52431484b865f03ca09bc86488b105c21054412887111f64b02001c3f5203e01d485d864507923cb421580c10a36101c44688f51016222447f87f503fa429c862909702ca01b403490c70a7e3f4403d8f8b00060964137927f019d059603a8f2d03fa429c62f81650a7d0fd603a90bb0c8a0f24796842b0182146c203888911fe22cc3fa888b120221fc0fe90a7218a425c330802b08b649cc03d90b3079e431c62f90cd0a7e1d9c17891e70aba07842fe84f704da0fd2863cf2d00d2431c97440c180ea3cb40fe90a702d203027c5c2f313c719740f140c1a0be03043edd01f00ea3cb40fe928a8193079c0f282ed2379030603a8f2d217610ac0fe90a7218a425c33080c100d23f4406490cd05e619740f1845b04de149c93540c980ea3cb40348fd1085614b406480e1218e3e2a060cf2d020200ac03a90bb085619141e481fd214e431484b8c5f219a49a4296888b1112223c936890111fe238c3ed87f5104601ec0a282e103ce078432c826d21923f4425a89e3018149ce1e3861924e54a360cc81baa50720a41dc526f87924a62085c6d10b16042c27a450b820e162a283c50b0a0d49ae86484b51989492e28083e1878e0f82913c655255d432e03682ff2495431e862909700ea4a0c94650c580ea07ec7964e5585e622c2729c05520be320617888b098bf197495948f380e2465229ac79f1aa514c629a853088230f4420848df8b56144a208c41708210fd67e883f501c2011c7c54075a18a237c32883d100ea105c0388410801b191c00648df91be23cc9474c5b8c9a19b25ffc3df0cd923e633b86b691e742ec214807491af240446b48dfa17601d420d90b3082e10a446f8f2c91d7188c28086ea91bf0104040480791fe201a465c8f511bd21ae110861f08f24a6a119c90b10d60cfa006c6770e5223cc47d890110e2232c41285fb001a051203ac07500e208ca246c3c3053508ce03a90c5046605cc24648b7820221a627e803702391236862848d00e9207e134835e8ff713fc2ae472b8d9e1d3a246c23300da1232393c4b50d6a0502246d05f1e5a42ec337875b0f021e0c86690cb0a4e1c9c96a40c980560404064807a8467018c11943198c524ad2060c0c1001d050632484b5247103263fa88ff103e1ffc43888930fee24043ed83c9080e050420185f70192003a119c06d046509ae30586c284673cb485390bb0022006c00c8e551ca6417c13587fb02ea1154293862d00d219bc7e8875b01ce038484b8f8b031e08cc05980b5047e090c1f1848d026e0ab445b90cd25aa0b8c4488889118a23fc43488f911661cac18c48b78ca600743be92d305ae078c36b826f0d0e1842442c52d05c649aa3fdd0bb20be3cb485380510022006432981750a4e22dc866866f0eb607dc84b87fb1112223c47f88e30fea22cc411807b0abe001493785d7028205140c7819905c202cc0dd829303c51fee1e484070c92432413781e30e720372337c653110909ae79690a7217609ac0ba90bb20be149c02880110032194c0348fd101ce038484b8f8b0466063c05a80b3047e090c33787fb219a14fc96a82e3111e316c47181db10462ffc06181468ff7431c3298e551ca61df496991f92196078c3cf826f0906317c1858c808cdf431c72a866f0ef218ac8fc90cb0f3e3382135d05f00a20074329826b0cde1d6c3fd90cb0efa433445bc2e325711fee29383c9244e157445a88b71166240447188ff11d6223c3fd881f080e01ec2f385f3000a1bac183814484d718b431590b3258a432a03ad0c500ea3cb428c826aa59b0f1c966426b80ea3cb4862817302ce) (q (ReplayFast.packedGroup 6 0x45f4465811904cf149c6874119a0c64024466803709fa17a41f0408780c6194c0f382e103ca113c224841721624074852905d212a0f1c01b84fd0ef20164482826725961b2c8608523023219e4043846d08c64bd20c8c00312160642125d05b20363e3c293905a8323059c0b9816d11fe0244031865303ce07942278449082e000c858901d214a417402c8a95095212bc365827512621de408ccf89020239447278e4b1c9a0b8496592b30a424b4c1b08191023211ac23980b9049642fa08cc03709fa0f7498788830bb6206c2b681191062062a498c05912624bda54ad01d216213f43bc932915362a543be8514812305cc04848e588d61a92048c8e50122016c00184ad07f223fc20b845300822a5c075923121324c743229239111e48748db88cf25fe426c319849b07ee13dc0b3855d0a4e415a35ac05b0282096c35a4a979f062a5a7e8c5271f1f4b142014a97800602442568a970a4e059c8304f838122239400184ad02ce2a5c293905703f241627bcc2a105a92396031816d01220fe4482800311fe105c229804102ce239448548e98cba0792472c05b095a4c9c44782df11ca42a483090210a4e105417082e303ce197486848e5895a4c9c44782df01ca016c4748f791fa21dec32e901920b2079c080852711c93de62568645264e4874467888f117a46dc16f888d11964bfc33185e90bd63de412c86b720c6434c293849b21a93de602d81e503c219741708f790a4e051c0618c0a9ef3419496a872891d31914993921d119e22344658f87252e3e0c7c78f790ef6040433188e90bd2030c35b490b895a2a62048c17301224c8c4854d11841a18424f5d32109ad02460318003120a1b2c0b980908d97465494540918122018c8ca93148123000c54c80e500c6241447f841702ce4c8c7268e51217a114c860905d1f1201043208d11218619740f281e7074e099c17c92d32512064405c80b307ca126c04890bf0d961ccc30a92ff0cee27b44f591469a231c5c294878d1a214cb62948728a65723443315329a0ba4acc54b532780b60504201852720c54c9628683f6a1ab43542ae532380c64652990c641114e22ac46e88d30d6e17a4331531fa566417298ec77b0ece424447d90a0a63745b43315319895a2a5a90ad2152285463630f808500660884051918d243d4c5e32692baa62b42f43bd90a4a43311cc90c5313a42a135a988c4fd0ab94c3e2b0917307b94c3627e83dca61718ac327877d0cd54c262d285e4a60f0eac1af5305a36e223a97ed2950a4a4bf2981c5a70f494c062ef8002a1ab13dc1fb86330c6e408c27f90d4a5ff185433152fd911e46dc2af52fb8cae466297bc037010a11d497b52f990de209a973d2e710e14bde1e3810109fa1f5c97ac87d07b94bce3bc9090a5e3168c288413d827a1f72977c5a50939049e093810ea28700cc8a152ed8c460f82975c52921414ba602092e58c5a0fca970c61d0f3e1bb296fc03724f94b562929064a58b223c16f841491ff23fc960c03b253148ae2bc85e48e57193c3be872a9e5b29d409f8aa4998b19640f38025197f0a9c08749bd8bce487a47fd2a502ce000c47f89bd1ede3f347de8475215e3f3c2938cbf02da3ecc27e92c1199926f600192a511fe059c796927f02da48ac02c8003198a42c47c4901d078e00cc0428475020213f41ee887d0fae26dc4de92c18b5614442c0849ea4573e0c82e80e524553cb600192a511fe059c8578f2d00b205cc0b68cc5216242f47c4901d214a0f1c01991430c321dec042810110fa45f43eb88d10bee198a95cc06312093cb67c1906120ba416c32284ad00b600cc7969142998b12b42938cc4a567149c29490c2a42b22ac44048ff91fe01942099214a55720f42b652a580824a660318080a52f149c7c1528f919e198a945c4b1095a4302943c50d0d8942be032840e9fa33f448578767215149fe0328412a4ef17540d652758b9a1792939c467237d49b67268e510b15003e16f800ea4d345f41ee52498c5219b2918c0eb01ca3e1290bc7d710f9242e48590a4a42b10e421690b4a40b191491c51c58c8a48e491884d8a28711d490c50c78f1e1b3c3c64fd18ed61dec868490ba12a07e485e490584de240632c81e491ff10b421090b091fb206c00744138ca2104a048c1830121042e8a9810a91ef197492448f580be46ca412c655104923a602e926c91c70dc48a148cd8c924712396c05d0e5923161e78fd091870f3c93b48c1879249a245fc795242d1eae3d5920490f7131490a418982f206220cec17b0339068e0bd81a28f431e443d041c9837a07220c5c179031506360bc818c830f05e40c343db878e0f6a1eec3c707b91b1e18286c6834b05ec0d241a182f606820cfc17b033d101e1e484068f671e4c3d944038792100a438c433218d20f643d883c906321ec41847e790e21f9a3ffc8710ffd1f8e46287e29173231445c4891918a224244dc8e911352046474881090c723f4431486d920a21b23efc9050fbd2266482889890df242c43748659216219245ec8e311ed22ae47a88aa90072404401446391fe118a3ebc8ff0fad17ee46685fa8adb230c2b64895918215b2437c8bd0ad921b645f856c88c72254231433f90de0cfa3efc86d067d003e3ef800e8faf1f5c00747e38fc6003a3f3c7e7001d49c632b840c8283016c0a0526787a2) (ReplayFast.packedGroup 6 0x3c16015843511fd04f631d8fd0819301247c7400f9e0a44e40078f6d027a43ec0649055222e41640f690d6a0b319643179225064a0cac0f3801103ad415600781f71ed9407631587832449406e36982aa9e0b04f4782500980864a8a803c63b009a2332782c00f1eda07ec87d483f809218e416981d6880718ec02683f685df0aac30081d6827b0324137865907be0324137865903ca00440f1800f1eda3c14781813d227207f40fa911721ae0bbc176883e827b003c7b680c91e0a3c0c9129007222e07c486b81d503ae08e411882a106be0eac06e40cda472100c06685f70279401e1918298820f041c27a4fd78c1617fc3884fd584da0a527e8c04d11e13f3e8b6921e9f9b09b495f48c58c5a112c4624fbd80964a1a462c04711893ece0a28faf8a3646627c7c62f1f130b340eb472780de211a284c627243d0efe225866c865f04cc16c42cb88ca1a1a11fc2a10601083e0d380672479032689d800f1eda3c14781820f00220b2c89c8fcd065e3ebc02290d703da07c487d91170ca603241df823f05350cbe1659139004e00440078f6d0a1243ec0fb81ed01da445c86b86532326013402481e7211e44a482a82e100aa040403d87f70fea45f403b81450a360cbc89b91d10a4e44c2197c00f1eda0cbc39391308a130b2c89c802700221422393d1c1226e11d42314509801e3db48ad91dd200e0964029808501c21c9c898807b0fea201c7c742cb804e0044009800f1eda07ec0fa90fb21ae01340248045225241547d78437059644c40078f6d091a401c13680d8859718640078f6d086e07d486b81fb21f607f488b8f051e063e2432f90070192014c0708239059601ec0e987f70c7245f4925913c841f44ec0078f6d1e0a3c0c1078faf0a123ecc86b8fcd227207f40fd842b222e43ec7de91309f9b3ecc86b862f082e003c7b68429226219443364fb3801e3db420b81f522723ecc8988071108d3ece00784291ed9394603688fc8a13003c7b680291e0a3c0c72891310a12401c02980e100f61fd44038fb3227207f40fd81f5222e43ec86b8fbd80e2197c0648239059607427d9c00f1eda0384042805300e2477412c8f8f819e12c48e091368a133e2428491389f1301ac0078f6d03f643ec1368f838cbe0792728c00f1eda3c14781848d200e142489c81fd03f607d488b90fb21ae01a413681e103ca0bb417785fd107f075c0ea82cb04620d7a284c50922b643ea284c00f1eda3c1478181ed21ae01a447e448d80520384160432f8c92015c01484ab01de09167279238841f44ec0078f6d1e0a3c0c10790d703ea07b40f8802d227243ec88b915b2326194c803908f048a084411f80c900e244c424681411116223c8be883f236e0b04074913707860a640ed85090cd60cbc30982ad03911426246875b0f0644f4293927d0aba44a427b849108960fc2246c00f1eda105c212841f0a110b060298e50848b003c7b6820f21ae07b487d81f1091a445a107c245041e445a122c00f1eda07dc0fe90fb227208ec485420fa276003c7b68f051e06083c87d81fb227218bc47e81d700e201a41679131200e44f425a80e706561db454d420f848a08ec0ea870f0bfa17fc16080c9237a00640f1820f05de0d7a728c1411c9f48bc03d424585960912725c63903ad2a9e15083a706012a8e2b7853c952f0dec8b24a95829a043a498c03f00c623f2485c62f03a9240625691c491ff13f41f04245848a0742284d137225218b446244a18a4e1084203400f8a12128403e807f001e43ec7828f0303d6435c47f88fd227123fe00781f921f523f6329862f119b079c0f281d7118e07523f0c63b03ad14260b9800f21f6445c0f590d7095f00fc94c400f895e401c0b6905500c6003c20b87e104ce0204894803f0076435c7d781bd010a10cc20d9139226222c4207850902ae0c94847911700b20ac429047e1a26e003c0318439085a44e4254912884cf01042268080801f12bc80392b92276003c89884b502ce423c29f8266894f18ec0ea400fa57244ec031816d20aa003c7d7803b0102110c22491292272190430c887122fa23442538662801f22c4170806302da41542579007010a00c43f08447081e020428d8041007e055c89490d7211e0f1c0de80590202003c0a247e1a57244ec0b69055095e401c89b84b101ca407c2218449225244e4438847526251b2e11d81d48a33019428c46798496149c2f4c7e1111d0fd6080808500620f241fa824a8bb700fc0e84521806e0f1c08088fd116d12be250805f1e0a3c0c25790d7007e1f6c13685fd03c207540eb82a1047208c41af83a901b512be0f9915b227112a6020844f0101129e3bd84a182e6445a236c4a10ae6129a231c03726190b7e5538aab0a8a2a8a0f4c2790cb207a213ac2791201022e29392d4810f018c043808b232a3f3a045c08711fe105c0458fd50c92059c7de805d0a4e092c44782df00c605b40b98fb31f96105417082e303ce19747eb408b8792018c20b865903ce0b840b681671f663ef402e8527082a0b7c447824b0bce19140458fd3089e3f32125c05d24dd0646377861082331dac96640918d9a49f439488bd1105021e04880630ca6079c17081e504b223fc2278417000605b40b98167032203940758087095a016c08c929320ae3f4480b4119882e000c256805b0496105c993888b111a)))) (q (q (ReplayFast.packedGroup 6 0x25a410f834706b2094c80e9393218a35dc1108027272e4e146b9804b1ac218844208805273245ac6ae5399810a038c05153978b1215dc1eb841b094a2eaa9c9c21f12820d1c1ac8253203a4e442c48577272e0f5c23c84a527254e5e9c28d7308964e560f78d7ea727087c4a0834706b2094c80e822122d635740718a4aa72308841a3835904a616242bf8577094635ec23b85e50bbe2ee2310c621044207240f581ef056e35bc32c8d7f24ca362a48ac9151d5203c4525501d8b1215dc6ac8041007e00f4252893b1b3607bc6d8901d122a365c6d2938d8aee161428884fd176d40766cb8da50aee161422891c11b52144420d84fd199d25064a0896903f636c43268db1068e0d6412981ed03ee366c6d081e70c5e074c5e6c31f0cd525064b4821f068e0d641298bcd271a250480e81fb22d6377a80ec1fb203a3ab4026938f83da395a80ec0ed083e40724a0c94103f63b129c0c479086e487a4a0c0ed0b1215dc32b91b3082e10fc252894122d608849c08dd2928303b480e8940a71b2f349c6847703f63b5a5e6c1ed17994e360768221068e0d6412985890aee128c525525d885210ec760520388d647b432683470afe0d3c92e87830efa480c1e287bd17b22ea43e38bdaa31b05f456185770b0a045c2888bb6979b07dc4b4864d01da08841a3835904a606040c1827503ce2f348e7862f218619ac8e4831f082e3744743901d88f246325e6c64d03ce0d1c1ac82530afe1614723919318be3864730901d0a7a397c2948761064a2f329c4c3550b0a317c9c4538b91b6471c90f5389a6fa1b6a9c3c0d704f54e169c2804d008235a29c2cd73007e39229c0c479149525a61ac834f12d22e2e8b5827a92d325a45c593811ad207ec0f286531cad4e065c581ed03de07943298d7e977f015420a4b8b92d22e2c6cd81ef23ba36c25c5c5770b12087c02084a5068e0d641298969270224ec0208b8b177e39225c5c04103de2e2c23c91dd1d592e2e5c5828714954e0672e81ef270125a610f834706b2094c2c481810aee060c8e7803f094a25a475a8db91b0e11e411080ed14954e068ee8eee92d315dc2c481830302473c252821f007e0d1c1ac825312d235640f2865303f636c24b4c22112d22efe23c8b8b0afe0d3c0f2865d0f822efc3598bb492d335cc0f28653128307ec756493b92764e046da493b843a088472c421f868e0d641298589030215dc0c1821f1cee36744a0893b12d2129249dce43044a06040c1893b08f2399c4b4c3cf004925066ce8e77068e0d641298589030205f42bb8183239e00942528e6708f225a44a0809912454e0e0c0818327054dfe256937ea70707543018024927706040c189690049245648a847708e6369248acdad08f23aa210fc34706b2094c2c481810aee060c01283cf0c06129410f8db5122a075472c491582fa087448a421f8aee16241e784a51276087c4b9493b8c0605f49c18221122b25a449d809b12294e0e0ea8d9aa703087c6cd537fa2d6364a45fc5ad06fe22fa2f4c5250bd24a529bec2cf03a54dee04f818aa6f30f541e8853aa6d713142c8809f031643ec9b553778c6618c428753758ba61cfc0ad853c90ef219c43b53738f364dc6341858aa6df16f43c981790b2a21b29aac4eb0a210b4e1699354a6db0f3c1e9849ca6d7164424053698dee1c1c30853678c0e17f4388536588ba11543289198a6c716549af53618c6e3ef447880ad032d08be2c0857b0a7908ae117833304554d7e1b8809903154d76270846ca6b716bc37d9359870a1ea296ac5b525a94d5e09582daa69b0d94140934ca6ab18e40ec5353875e4d4639b934f8ba21ef29a6c20304594d2e272886ea6631d2c9985349825a14429a3c5cd268b0ebc8d453438d66098a9a0c89b10714cfe87190d521214cf62d3917ea6771b9415e533989e6043a99bc37922fd4cd62b8853ca66701a40f0533182ae0c02997c86305754ca62e89200a64f024c11353238c6a07523f8c2630fe212f296bc37122621b94418890725ad084e10982b8a6431b5c82e41a58196069298ec233109608a298ad2f704c54c4e03681e0a61f18d40e9530d8e721ef297bc83b10b54bd619e82baa5db18e431a87aca5af1a3c2ce87a0a5ab0e148bf484f90c6213a240c46109014b3637e87a8a59718c495a47e38fc617ea962c29f060e0af2918c5a7070617341d5917f0f7a46a434c9230a57f1bec94b52b38af6128a951c63311e14a5e1c1928b8b4e1ea2943c1330a2506961ca85c3027e1c740d282e924ff219c41b526f8cb2078a925c06904f548c632a91f6a45f13bc0875211849a18d40eb51eb82560b628e8c4eb0a75471623084bca2eb01a4012516da35612f2486c65b081914ae06585c70f261acc25e88a1114a1fb4436883d121a069429587b2a28f171c09f83fb235a069289ec4eb0a1d44ee1a6824ea27305e40bd8abaa26f43ec23e513186d6165c04f9129822e063288bd16718b51fc63f888a4a1f7226c41650d78cb6454286ac63903a5434e02481d0a1a31fb425c50c38c5e074a860c09d01860a0c0d19211217f204441c50a989fa00dc8ba83e0a11f18bc01f81d4a0cb112493f50638c5a4b5a081c0670205417608282aa83d301a40f45059876217543de50558b9a1ef27e8c64d23d53e3e3b787fa9edb1404976427580d209d2135c60704d5) (ReplayFast.packedGroup 6 0xedc645539b8c520d542c2867d262e18443c187810db52e2e37787a8934f269c73393a91afe186c2bf858503ee4e6c749865f190240724d3ce672752269c1ac834f1d8a2e2c9d753b183ee3a4a9d7ce67275235fc4d38eef0c3636c40c1817f08521ad406f8ddea75b00a40178da4a75736946d48dbf1b2e015c27e85e8a753269c9d2d16b27494e9e1408a52a74b0d641a7827b23b94e8e0f681f71c8d4e863c1866aa73f0d1c1aa90c32706012416c5389868e0d54329866b21864e0c0f386fd00920c7c16c49a7843e19f44d3862927114e5601680291b354e26326857f069e19ac0f39203a61a1afa4d3c21f134e399c30d92031afd0b4e02482d2a4fb4da43d452038cfa07b40fb8e571d26196431a938327123bce00b8610934f399c30d835903020d1c0c1824d239e4e544d392031b623ab401480ed03ee4e6c7498ef70cb209d40f391e71bbe0b8471880530a5201ec3fb87f522fa01dc93e84151de620fc703539b83ee317c7495203a736480c10f539d8c9a1afa901c57f0c9a19f41a79202a737193410f834706b2093431a866b0c9a087c33e834706b2093431a81830302473c2c4817d069e15dc0bf87810efa0f143d486a50cda46440dd415f8e72057a4d3c61b1cce087c33e834706b2093431a9395030606048e78d731afe19348e089a7004a18440248d610cd613f43ad8d7703ce09d43998d5d1b1e016c2f449a7a38219340c18181239e35cc31a8347069e15dc2c2801703ce075c335831f1ade4e6c3be83c50a1e362c1db84fb134d4e6e6bb857f0b0a363c9cbc5390a4a282a9cac1830302473c20b90c5272635dc20d8d72a72710d42148ea29ccf186c0fd8e672412186a9c8c4271aed399e73381810306473c21e84331ae545ee319917aa71b12b48b58dd2a5c703cc0768daca56b0a0452446b5810a038c25a86b4a4071ef435f4e678c3606040c18e67240635cc8e7920983de35a2901c1fb0c3545ee24792b49ccf186c3ba8e669cdf015c2034e6783f607e430c8d591ade00cc0f78d691cce21c493e8d61107e362a733cc5f1b1e190c98d48f58cfa48d230dc8f51ce6186c7318e6703fa35aa733c8f51ce6186c731821f1cde45ec3bd8181030600941e783d11cce39ac30c816d02ce37cc70d8527215145ee01f81f31c8539be219917b1cdd186e90188f51ce6087c30d8e6f02d2386c0c0818302e600941e783d11cd611644dfc527137d480e30d8169030215fc0c193790049186e47a8e730afe161462f8e832406386c29e861b082e109c2078e6a8c3714a43b3861b02e635aa30dc61b0302060c0fa8e43239e01247338df31e0a45cc9885203830215fc2c2817f05e30bc40af8c810a7139be20b84330872399c737918d8c6624528bdc0411ccd407629e9198979b07d47214bc58cfa46a25cace4f1181186e30c861b1cce013472149d380ae01547358c811c35245624783f291eb36742c481810aee060c47a8025079e399c48a8e6f093e11d4737857f0aee17942ef89d2922b36740c1818111ea009449d821f0c5224525c9c7810cd5245633689150cd52bde27d85e8922b0f4473584511ad6015c1e78e67083600cc0c1817f122a01ec07080d71b952b1e1e88e6b079e399c2bf85770b0a1e0c3c08e7f0a1e3a0c29c84fb0a4a27ea561c6fb0f5124ee0c0818325c523d610f801711e9245621a87f70fea45f490e929f248639fc3be8e8291eb18a42bf834f0ca619ac8b588f50cfa1afc904861091eb0d641a7827b03c918862ef8cf6844b1bec289421f86b20d1c129821f0c4239dc6ce88f51cce01046b5804b1be60134721822502fa15fc2c281f503e224547398e6318be464c3298e830a7a386c0f38529158e2f1408b831d172924560208d6b009a390c02585770b0a0fa428981f503e239cc731865324c923d63108d9d1cee087c013858902fa15dc2c283d70c3e11e425288f5044a390c01f80491ad637cc28884351e0a13f44438af7197a1ffc04c807b00ae01547358e1b232a10240ab81e691eb15dc2c483d7094a18846ce8e7708f2087c1a3835904a623d40248df307ae4e3247ac5770b120f5c25286211b3a39dc23c821f068e0d6412988f5009e05bc6b58e4303e2398a47ace43007a37cc47a82b102e6398a47ac34706aa2e4a420c3d7082e46348bd921e8c43087c1a3835904a616242bb86211b6a21042528eb1122a360c01f893b1cb223d45618a4b1db611440f78eea949703c423a8a4a958725a476480e30836292247ac621068e0d64129821f10823ac448a8d83007e24ec2bb8589094a36d447a916b1bc2038c8628447149611d476d48f58c42087c48a8d83007e23d472c4969a2d6378247ac359069e07bc775865303ca112447a827a922b18841a3835904a624544a0c1fb1dd524560f68e590c5e07dc0e98e970ca62f340f34841809a010472c81ed1b05188610f834706b2094c2c485770b0a25a44a0901d04421884020803f007a1294288884115864e1448a845103de3ab2561c22108f22edc5258ac301c645ac6e148418b0a15dc020803d0a221624252803f203a08844208479176e2b0c9cb90c51bfd2b0e0be8ac3068e0d5408b8b93972605cc16a48418082088426e89148c430d1c1ac8253043e25a44a0901d04424e449c9862108f24e146b9804b272a11ac2bb858523da480c28946219282)) (q (ReplayFast.packedGroup 6 0xd54314939b262e48d43998300843b025c0368d650afe16141fc853b14be08742938d591ad6186c1ac834704a6360c1108a4e843b0d6405f834f04f6025c0368d591ad601440088805100208749918d68900345ec6b9841b1aca149c2bf858507f214ec5d7880106321162402c359017e0d3c13d867d012e077c0368d650a4e35646b58051002200741a385770422093431a81d7100249f4352480188d6123c6b9803308364e644008805243a22044de840694bf025c0368d650a4e15fc2c283f90a76186c52f49158e6e14e230dc61b122a2d8407180e71ab12d8604b8b6100d2364a5b0c9150c3603b46ae8069012d2cc63c09228922b018c04b461b812e36740348dcb01c2018c6b544139662031c5b04097843e025c209861b114f18cc020844d1229186e04b8bab007e229c30d81f903de05cc7234bab914e025c30d8181030600940fc8a4b87a215fc2bb858502da059c0b985111bee14ec70f8e871d1613f4493c52713f523860628d92914f025c4d388a71d5a36c430d809722d6377c07185770b0a05b42888e0709fa2a82453c413012e087c31484511083194c3364413843e229c32c841310823b5c49d81e69083025c4d384131d52229c32c861b043e06042bf85770b0a060c0f388410c6a00fc0eb802507a23b040fc8e8f18be479c8fa82cd063e3b9c71585431dc6380c28b852d0ebe140469348418826292c30d4413812e269c4208c2f0826108c2178ea2882730bc42088a70cb2079412c861b124e03c43588097134e104c75193a90c8a016c04284ad11c1104e0c181811756009430d892701e216242bb8097134e127c2094bab985e186c420821f012e269c453865903ce24ec13a892701e200fc5d584752286220445584d703de37242568e4c985f025c45386590302060c1e8802500fe46ca5d5c03f185d210610f85890aee025c4d3849f114e19640f3893b04ea186c49380f106b206041a381831d5a11d40198da907a2009401f803d049a395c703821d0c4e21042168baa9b53377c76284ad151524ee32c867d0afe0d3c49d4927914e196410f867d0afe0d3c0f389271b6224ee9019316924f186c45382751b2603ac04b8181030624ec01f802507a236a42568926927707bc6cd48a7a74a025c30d81810306229c76b893b07a2009401f8a4b83de000a49dd3a5114e3b5c76f8097134e3aa46d6861b030605fc760841d0d6a035c6ed48a7812e0d641a7818302fe229c01f893b2465229e30d8097274a229c2c48577134e127c1ac8347049a48545258c2f9d5a07bc72448a784222a044538fb2950300fc9c148a7934e229c540842f1b62087472b4a818afe16146178a810cbe485410e8e5703f2391c92ecc81203b317c80e4c2f934e229c61792159b3607bc6d84c2f81e2087423a8e571cba48546175233a70e07927d9cdad043a000a453c8a71b49399e1928aed82ae1cfc1804a818b1215fc2bb85851b5208749364a498cfa4ab24d3c18103060f3c020802491532a04517809f1491229e10e8e48882711d44914257807e009204bc9a704ae35ec2098ec115da186c9718e67012e015c0c0818303da07dc0018e8f239e464c62f8ea91c563b9c20f8b9484af095c20988a9114e3ecc23a937f1b513ece9c68ea2914f095c45388a90c36269c2358e670826025c10f858906b206041a3857f0aee16140c191cf049a0c647d981ed24d93ece25581ed1cb92bb60c08183272a473c9d648a98c36269c45392e31531229e12b846b0c36399c4d38413012e087c1ac8181068e060c6ac8d7701e211d46b991cf049a35a418c821d2465095e10f861b1cce269c20980970b1206042bb818315da35647d98d69239e127c6b982570c9a19f46bb86c319ca12b413c8d5c84af35dc20c803301e2060c0bf8d870956192435a8c2f1aba22a445380df22fa237412c8257243d3ece576834706b2070c1268d590c36087407884131aee3ecc919cd87095629327d9c34706b2070c126861b043e399c4d38413012e18a40c081830c9a0c6490d83cf0cda0f9c0124aed934e104c92e861b134e399c20980970302060c57681ed1f66366a576c61b03da00a430d89a725c6399c20980970b1215fc2bb8585246649b402b81f71c9e2bb29d4ceb504ea374a919c9a70c36399c2098097030606047d9d1cf08aa4722617c4ab09ad2bb62c4857f0aee16149368e4700ae464c62f8e19118239824dcc1f71d15025e2c4818102fa15dc0c18db11afe3b5c762802925c610941e480571f6630bc10e8e57239e127c22b8ead15da26dc4dc8097004a012470392c9022b45f43ee811507b930be6d88d7f1dae3b149718fb300ae10940148589030205f42bb818303da395c8e7849f08ae3ab45768bab1372009402481cb1c0e30bc08b807b24660f727d9c181030611d49d48eac8827399c30d84131afe3ecc0c181812753473c9c74fb38c36399c4d384131dae35fc971818303020f4401280270cbe3ab421881ed1cae012470393a91c62104402a810100f61fd403b8fb2a75332049d851cb8dde1b6a209c9a70afe16148e593a91902317c29e936508254ea630d89a7275216242bb91cb093e0d1c2bf834f078a17949d781f71d1e3a1c310c4750c414ebe2bb857f0bca36b46d083b70bbe32aa9d4c589134e15dc8e5849f0c3635646bd8d7308ea35bc1a3834f078a) (q (ReplayFast.packedGroup 6 0x15dc288862f068e075c1678e9711523c0c367917f0e1522a63b585e8900f1d6c3be85e9001d10960508edb0176095c77584511b06111476481131d6218bc20b834706aa3bfc94f887d243a490c781864f084a075c5c982d8884b02ec0508edb088a3b242288d83082e044c7588eff253e21f490e92431e06220c8db84fb01923a5c3b9855d0a4e109212bc1131d6202ec0508edb030215fc2bb85850306095c6c184471d92201c77f850f09f622a403e8163004a38d49bc89269153028476d80bb04ae360c40381131d62111c76486450c32105c0c0834706aa060c705803711fe21f490e824b1c6a0184012860303ae05ac16c48078176028476d82571b06111c76481131d62186420b91f51d2e1dec41f8e0b215214942938f03084b202c71a42579282044c0398661017604561fc84588227028476d811301423b6c05d843f1d9211346c1805708963bac3228417030215fc2bb85850306045472c91cf009a18ec12b8e0b03fa01a40368e971bc238d429d91f10a4e0fd477f851309fe27da12bc1151cb218ec02680a11db602ec2268d8308963bac0fe81d7059a3a5a08ac0a11db602ec2268d830896095a089c4251b6903363289062817702ec08980cd1d62028476d8807022a3baa403c0cd1d6202ec00885770b0a07d40fe8e591d2e18ec0eb91f1155a23c2066c0bb019a044e0318d82819b03341eb80bb0afe15dc2c2807100da3b2471a81131d2e05bc29d8e0b0a22149c27e8ccc822707f40f88eeb23923962066c0cd086a360a066c0bb00ca106c76440bb81763bac4038eb1086603346da80bb1dd6201c758891f22d63784042861900660f1c2bb8589094a0d641a3817d1376360c07088a9145e247412a80490396382c533811702260f8402992169377247c4038eb10aee162406684a51b6a0d641a3817d0b0a00f401f85111c16095427e8aef197a027c5d6491fa2d6201c75880bb1dd606040c18de1123e107476483d10049247e0668db50302060c48f80e10102360a403c18103060f3c01281830302473c72c80bb1dd601040fa8d82819b02ec7758807019a250676488c587a21062066c0bb1dd605f40c180cd100e02cc11d8e5903ea0bdc6c14807807601146c181f51cb1109602384912489033605d8eeb01423b6c1df84911d62107473b83f901763bac1ac834702fa15fc2c2818303f6360c01d80b302ce093c71a853b137e03321dfc359068e05f40c180b50172011412740bb81423b6c1df80bb1b064704764857f069e45ac6f084b51df6193488b86710cda18bc3de8e590f0207c474b441f883e48e21dfc0a11db602ec6c191c11d9206040c183bf012e39dc4628eb1083e26ec01281ed008a39621dfc0a11db602ec6c191c11d9206040c184dd09c20efc4628eb1083e26ec01280af03720a6a1dfc5890aee129408ac62d0ca60efa05dc5890aee0bdc25484a509b9028605d80a100c6269a05dcd831282272c08a8de11b06014c07480bb1cb200b476484ad084a201c74b8245146319243258efb1e0609bc7c548079b0602ec40349cb9b0602ec72c81ed1ced10660c0818300e20092050c4c30aee162424e80a11b6a05f40c18419086300ec05a44199d6210c47648419022a378425684c31b0603a422a8a82928302ec169c2d31cb110c626185770b12127405d8e59014236d4922803b1b060b4e0fa81f11dd62ebc74b411580d245aa05dc0a11b6a0114261811500d2018c038806d1bc2360c76484ad017608ec73b82d30c5e075c21881f71d2d10c671a8ec90afe15dc2c280c9059e382c77f85130a76149c27f8d0685a725046c140bb808a16240be8577030602ec253849c822b02846da8183008a130c2bb85890302473c24e92448143024c05081151bc1095e0fa8eea822b060c0bf8069043e035613680d481bf09b406f40cd8302060c12b40a18142360c07284c30b1215dc04984a300c6269c10f8eb1257211d477d84b11515028607284c30b1215dc04984a306b20d1c0be80a1012e094c0388a311d910286014805301ca021426185890aee024c2518b951d2e033477d84b1175645f4401880703fa3bac5e08eb1078e11d421889cb243e02840518623022a084477f82d31c152f0684b841708820b04764480783e23962066c02901ca021421d826f00a6241458f806d1d9238d41e484ad00f61fdc3fa921d100e03325d7d1930ca615fc2c2807120392e5607280290afe16145ca8efb149e3b2421282c0972b014c21d865904de479c58f8f8b1c6a3b245ca800e9757222c40480530962033c12c8b1f1d9210940a04ab5a3e2075c556c2cd0a252aae20b807a946312b45184a7f8b92068a06fc18302fe01a406f4a7994fe29e455587cb155929fe5d58a7f0faa2ad25d5c7cd0f9229f25b0c57f069e46a2215ce73085639aa58fc0711f05297e43a83b894ab15fc2c28a4f80e2197c92e4a4d98be14f251bce5d03ea3bba518ca31149a027c54549bd94aa28da480c17d02fe06ea211c4231201201600e864d2735087604b821d1aba019c6b2806b1aee186c2bf85850a76149c552421d812e08740388d76843b0fe430d80970afe16140368d650a76149c10e93191af5087604b806d1aca149c2bf858507f214ec6ac8d6b06b20d1c0bf821d04b2096c6c3880504a6360c1108b1f01962f02402c659255d200633e8659069e) (ReplayFast.packedGroup 6 0x4e46b786290ca619ac0c0834702fa0d3c1aa83010efa1cfc6c582d7056606fc09b804b1ae613ec61f41bf908a10942bb85850a1e1104225893b1aee35ec6c38527095630da0cdc13902e905de02480ba8277013405d40d58142035431a823d03a60ab4231937d017601340248515004e004402281c304fa10942bf834f0b0a0bc406f8c5f120a1f0429e82c1033604ec6ef8dc31bd2374c21e8177253d066e7188e231bde38fc2868e3a827704ec2948ef71d7a385c30c8f0502ef462c45b413b82ee05f40bf813b037e07044b6894712ae283c1b8819b0f264c7209dc13b1c2e0fd46df413b80a614540bf85211c0e384c6fd8d97087a190c3b3929f09f602441e38085110e2db409d87e68a430fd46d88dbb1b4a143621e8767253e1b3447543f580a6038404285211d5a3ae421e8f8f23d201ea160c57f0b0a14f401393851ac235646b28d5d1b1e0f1c45b84fd0202021402c8529102e27dc3eb40d588c6109406a8d691afe06f421282c101be3572160c42505e235942bf834f0b0a0b0462f89050f82363c29e8d870a5223ba160c059002201c44038d772722356432283f502de358206ac46305e2269c28680d5002201a44df82c101c2201c6d842c188c60bc44d3850d01aa01c4762842900d226fc72b802d058226ec51b40d588c60bc44d3850d1cae00b402a857f0b0a317c77b853d01aa25a43fa807b082e10a42078ec492d3487492191951d89035623182f1134e14340be80d5137e03840748db11dae2506121849501710bc60c0857f0b0a05fc036880b05e114360fa8463128210f42868011008e24146cd8a3712d229547264969891a03546e4450d80aa07d42128463128214346f8802b079e10f42c481810afe15dc2c281830832009493680690c8a26fc12588930ffe01ec07088071b35143631983cf087a16240c0857f0aee16140c1804b08320094936806d0c8a3864293824b111e46dc28692a307ee123c22d450d89ee14342ae876f1cbd25060fa8e49128205bc6f84941887a07d42c4857f0aee161443884fd10fa220c90e91b71282398462f8f8b00e201a4137926d137e050451b4941887a490c3b38e4d0aba32042948e1888c710942318969128226224b4cd6f12d235fa231c425038618d405d823d009201140088027009a074c4828fd508c64e146ae8d6f1ac2361c6bf861910e21dec21990a910fa146c90e8141232a35da231ca3100a6299c6d88ead1c0e10d4070807b0ffe221c231846b14961aaa533c053087a07f46fb8da11d0e21c407092c294970d1c1aa82d90b0a15dc28886fd149607f46fb8e8709fa1dd46984a4b8b0a15dc2888e931d5a381c27e87791a6128c66ef81fd1ba128be11e863527121aaa403c17d0306201a4fdcc971a3a1f2c68c49cb9a3a1f2468c48ef8f623502475c8ef11d526fe6ef81f51b9126ee32c826f255d269e71881f51c31262674981f51c8d25060fe894092d307cc0fe8d68928335fc0f88e56908b194c92440d5830605fc06a4807848602ca3f2c63504920752212c16702da1f944038173030215fc2c28183108a2504228844f089214ec03180251312269c03185850aee14440b98def1c4613f44b48e1b012e07ac2128e1892d30d1c1aa89689313018c2c285770a2205cc1a383551bfe3a8c27e89bb12d30b4c4b482d5056226224ddc5890afe15dc2c28e6b012e07ac212926c934f060c0c08063004a149c505496985a6456c0434941900e4a62493c4b5186d211694c8df71c3e06042bf85770b0a060c22784490a223a1c29d8e8b09fa149c4fd807d0049201e314865300fe19b23f2c173100e00ec01f8041004e1f944228e1f1bee004401d809725723a6c32080411d0e009c864843310fa487403b824b1d163e0c458919504da0b8428d8dd1123b016420a4845802200fc03981f31c3237c49c286190ef610cc854851b0a4e465472647e5868e0d5416a8e311c0e3a4c72b8db102020ac475686271c0e05f42bb85850a2221a427e87e514d22b4442280990391201e0b98181068e15dc1aa8585030624747038e93100e0b4c16a8e570562018c4d380251d5a144427e8988923b2474403c1810306018c4d38025012e0f44403891f88a6020248ec18103060b4c48e81f300c6269c5258024923b16240c0857f0aee16140c18e191be2018c4d380250a2239241e8937909fa249c9364807892a4912212c24915010b4e01f80ba84af18a4354421f8a5a302a089c6550d8502ee11e93228143028476d80bb082e044c758821f1cb200e431382571b0611442238eeb1d9219140f98e9702d638d4125888b22fa23fc0b88e0a84af095c76481131d62087c72c86270176105c1698e350a4e07c474b81ed1cee28c4737888b22fa3c140b78e0a85a702ec03982570226116410f8e5903e2464c74b425785a6087e0898eb10176105c0508edb04ae00440138045007e012410f8d831c16109476484451dd621c440388870ffe01ec0298f8304da3782403c257007e360c0088045100e36d2212c257007e360c02b8011008a36d401380bb082e109403d880781c225a2212c257017600fc1fc811308b218bc75880491c1613f46c18057004e105c3fb87f522fa48747b692431dfe3c0c403922884af109441f80bb082e095c77580a11db6111476484511b06015c2128e0b02263ac427e88070b0a))))) (q (q (q (ReplayFast.packedGroup 6 0xb34034806d00a2186c1ac857f069e161408c81fb1d8a381c6d88e311bbe00ac04280cf01aa09ec77785431dee096c10f4085810a3b1431a83470aee12d42568eef1dae19f43d486a508d6123c051939310064b2208cc02d02ee066c05d809700d218d400881d50422037c0eb82cf059a014430d83470aee10ac7358dcb023237cc6ce8085096a00ac73d807b0cfa1fdc40187a911ca028a0cdc19b179a39ca0cdc1fb271d05de0168425043a35ac6bf80bb2411033e33e802d06aa161432c80df23ce04640fd81ed1d8a377c7188e570792015c07386350176025c6d8801d002200a4042923503ae075416682cf0422381c36d81011f160964067880924c6200c3ee888d0ff24e642fb841f00f611ac7568417212d046601680df085639ac73989d303ea191472192390176224c30d8d9d0ffe00a403d40df81be07f40fd8e6281bf4ec4739402d8c5200b405d8097003a037c32781190cfa4b6c98b4119805a02ec212821d023205dc73d81f71d3505de212802d0176087408c809700e207040df8069033612d40bb41c1937239aa0dfc4172391066e6e881f71b9505de3248425005a02ec10e811902ee00a404b80510c3609120bbcd9d03ee368208cc0df0c522cc206fc0df005a02ec036809681bf194c01680bb012e004431481d701be0cac33540df8c5200b405d80970022075c00e8359069e0d542c28301257601a40f1827b0cfa184437986da817701143f2402d884a15fc1a78653017635ac6b481eb1ade464c06f93171b0e03548d48d8f1aca15fc2c2802c81bf10940f58d6f1aca15fc2c287830f0214f46c58d8f084a14a42bf85772492037c08c8d7a81bf105c222844b1aee35cc02e88c100724a7205dc6530b1215fc2bb85850176390c9d191931c32015406f875b0f061e0429e8e5f1cc214a4924841702ee1114225926d15ee39220bbc57f0aee000c08cc5e52445037e8c98e190afe0d3c2c2931701aa39748d48e61005b14f401640bb83e207b473180df017603561ac834f1f16492c62f40bb869e15fc06f91a91cf6464c70d81bd0ca618a41aa85851d062ebc05d86470f6239ac2a18e7f0db60f2429686cd0c4a1d7406a40df8ca64c5c563939a81ab497c50886750c2102ee3298629274100b6294802c804f028401380d480a71494016c7b11a89009e0bb85890aee2114013811900a600b41e880710882111420c8baf1d3607c472e8045093e28ba029c119004e18a4329866b02ee1c5c598877d033602ec11e8011273d00b601381191d9a109442282c10b12037c2bb857f0b0a379420b8177005a4e5402941198ca62414137801d00da20040f1405380a636e478480e11c9e4a52016c6290ca619ac422841701be16242bf85770b0a02ec11e8049027600440e9929303ce0c7c6f28ecd1e12383c75a8e9b00a613f44544027805a18a4329866b0eb6211420b80df02ee06fc05d823d0092011409d8011004e074c0f38a2f063e11ac90d939f088a1df49d581c11ba237b46eb8dd31b86191c29281188383014c070848d00f637fc75187f709fa49a20dfc6290ca619ac42280df02ee06fc59881c100e24b1a0e0c417084a16242bf85770b0a0b040e041bf81be16242bf85770b0a06fc6e48e6105e214e49368525096a343a178c57f0ca6161417841bf8afe194c2c281bf05e301c4458919902ae14f20dfc17703e2211420b80df084a0b041789193037d0bc62128845058216142bf853902ee07c41a786b10f8200b431486530cd6105c06f81bf05e23b4c71385290f620c9463742f18c52194c335817701be211420b81f1084a0b040df93a1005a1d6c1788ded1b8a37a43d886cd0e590bc602b841702fa05fc24682c11b7e06fc97e83c323c50b060be8243100e02e4023849508a900b642284170ca6037c0bb862905c222c40f381e3002209bc05d802d03360b046f68ed3091a201c6df42c18c5205dc32982e103c609bc0f38011017600b40cd857f0b0a22c4036853b0cd6211420b80df0b120d1c1a7857716621df43d491a90eb2182c3538243038306fc0f88dc924da12346cd41bf9ba23a2c2468da08337397478481f116623a6a016c0df0b1215fc17088b10ca6078c13781e7002202ec0288845082e05dc1a785770b0a1c5c3e0819b1bca39747669243005a224c3ff807b01c2201c6dc419b8ca60b840f3806d11621ec42bf85850a76066c2948d40833715fc2c2853b1b8a389c29284b51a2505de314842506aa161406f88450ca6357420b81771662464c9d08d8f1aca1b6c02c819b05c222c40f381e31aee007440282590c9623043088d87111a19d43d884b511961ae20cdc4250c5205dc5988d8f0ca64e846c586cd069e15fc3de91931aca161429e8845082e037c0cd8071100a35dc6c387b10e5905de3298845082e109406f8d5d0b1215fc1a785770b0a35bc0bb8d6500da202c94981e71b1e1f046c382e10c8e066c28d853907a2110422284191ae635ec08c84b11ac2010c6ac849f08ea1ec4674419b9aba194c8cc8d770a4a4a4c6c38d77096a1ec46894177884a35bc31486530cd6037c6ae83470afe0d542c2813902ee0b8418382e31162079c0f18d8f1aee14ec008826f0efa149c05d8d8705ae249a0bbc1390ca6109406f8d5d0afe16140cd81771162078c6bb853b04de149c6c384b518c905de21281771ad2) (ReplayFast.packedGroup 6 0xff443c8d070d622f3c5bd8c170186080c480cdc91a2921e682c87390927366c68386b1179e305c1018d15018e098c42b8813150606bc58543fd87fa199443c829905222dec60b80c301b63f646e5830b092631c243cd0590e7249ba1fec78f0de61e343db87b512020ff2249c37b0f2e0a841d58c6f06bd0ff639b86550e06374c1bd87970cfa0824341835f10f20a8c16384f504aa162c24c84931ad5025663283fd23f631146e8809494270d4c1a283591a2123ae1a9834505ad034606880248cf7048c0124095812a285c33d87e38bfe2eaa33dc3af0f761cd438a80bd268a02bc6da85b70af615bc1b48bcf1ba60ffc1068687106a1a24409890315062c2c35c8a671a5a1b742cc87a087fb0ff463244e9854a1b6a1fed1fb188a37441fe44e791d64b7a1fec3af015e1aec35e8dd30cce1c043c740af854a1bcc8dd4095815e0ff404a43ff9a2a2bdc5bd43fd875e1eec50b83fd0d361a846eb43fd817a0ebc3cb8ddb037502560578ded0d120ebc1b487910f2e4d1405e857f0b6e17444638be31b6a0a7468a8cf716f6025423080c5098e05ec0d1883510721f7c3f6867b097902563c88a151426345467b8c7116f634e423080c50b3a131c09f817b0346074c41a83fd07fe2264481886d090211ec3d084e909ce00cc04a86230fc537b60578df11bd9208e39b88229be317fc2fe86030c020ebc3cb93450f7615fc2e888c70eaa2eae3808baa9bdb02bc6f6487989be35ac43c83f69bdb0ebc10293450f7615ec3438a171baf1064632418f85460092057c18f040a0dec1d787971bae180c35081cd1bb6093c12a8271015e02a40dd85d5035a21fc6f2c5d5029e06b26ebc6bb0d7a0ebc3cb89011bad376e102837b02fa16cc0588be304aa0b140cb418f8d760ebc6ed8271031e1a9411e863105b64d5c0dd8de18baa37820c7ca17040a0dec6f28ded039a18ac12a818f05b537b635d86bd075e1e5c4808dee9bcb376c13884df1bca37b40dd4def97c60a943084ded942e1aec35e83af0f2e05f45f182a50c2207349ab870118c937961d785d520b206b429b816708b5376e35d86bd040a0dec1d787971bb61a9431881cd05b609340c7c18f26ae06ea0c7c043075e17540c792471bc305840d64ddb840a0dec54b824f077e07346ebcbe3054a374e50b86109ba335ec6224dc9a4160e6498a4dc5904e20cc0d14dc38b66065a6dfc13314d12f363a48bcc90f335ac00880412332116a3f7c7ef10f136ee6ce827a9b730ebc3cb87490e863446688835e98cf319c0628b409b6b0e3c1c58b409b5b01144854d9b871a366a6d4c06b08b136860348c5e9b3b01a40f34d9b87162f9a6c7c0a30c22008406c4d8b875e467a6c3c16905e1345e152835e99d7030c0d14c19827e0672581cb03085633aa5becc1901862df267cc6010bfa1d5216eca5505b9303668b84c719f12d8e5b18c0d018a2cca5b1c0c3018e2d8a6c1d149077135fe02383f69af7353c6554d6f892a137a6b5c45d08a601948cc4d6980c607826b2d059244e02f26b0ccf701622c2a6a7c32b18c935161f1849c9a2703142e381a29a0f0a3c5e74ccda0b2044c05e4c6f84121b0a632c7d11a8d30de2ea83b10f8104d609a8196985f1af43084bcd8e8618425e0c09d0903131c2404a2f8d1e28ba5d7c09d01f12eb610482ca97571e3c3c4866708312e562e181a297271aec1654af7818a068a577c83d0e592b463e88d4e8d9701143654ac7827e170c0d04aad8b021272545c1330a292a0e2d0935e95030f9431e4a6987c61452533c37d02564d5c05d819694ab0d4c12a4a4b84a209541028298946f070c115473d8e661cf43084a2f813a08b2508c26310aa21ca507c395228d274e1cc90c0838310f40e0442381d6108a4dfc37126d526e621992e68fef18dc3fb49a78c824bfa4c4c289274d25b61d5933092d313ac9a4495786fa47aa250c05d094123fe01b88fe928f0dc4404464786fe191a2fbc3730bed23e60348fcc837f01940df450980721422460c63926f912d621a929e85930174460425b896a192412d88f8820b0b24082419b8c6e066a253c04d094d24ee1bc933c924f16d49ac48ef889e4ba2472c071081d224e3ca817d070a1eb434e86970b1613c43084885874a480444287bc902f4bd411348098b3e4dea403c59f25064dea402d0971ca60932401c37f02661c2416c48018b9a0eac3de47f986ca0a3c1dc47f787de16cc9b047f58b364d7a215c59f08551f9638185128faf0544178827901791d760d190bf01f51cb623085970ad91ae62b785790ceb1c0c94346478dfa1e9a312c27b011245d22fbc5a10315162622f841e8a5b0e9463f45218e6e1e22283c04b0a0e4a8a286c5af2691123635191f888c704b40cb442b8136062a20fc5c70f7a1ee41c486b122da068a20cc73525b10fd66008c7f05122a22178c3b124ed0b0619e838b04b909161c58281043f080c12e421d8c6223d20d4c1a9075e036a0e9c5c7235a067a0cac043032a4adc8044105820a406a0e0c619253e1dbc98d41bf888e0bda0cdc04b264905de031865d200d046632b86be81bf00448d940d5876e26ba067c0692479028e00e8610812f14ec3aa4085887e4632016c48f212d00ae32b86c2804f0284013802d02ee066c05d809700e200b40bb819b0c6a02ec04b801103aa084406f81d7059e)) (q (ReplayFast.packedGroup 6 0x353639c90588e431acc6a641358b5e04d238fc71f0e421f649474d6593c6429c0f0806d0a7d353606382649a77044469d4c65818a171c3ae4b6f98ca352204acd4d1ca616d45b780949a9b353472980951b3633ec5b788bf0c8e2f3c5858cf70b1a1a2404c8d651c9d366e04a8e530b622dbe1bf92cd19f52c8659087f516dd3536729837f1a9a1bf482f86470f522c2c67b86890b1a0d9c04d842b1acb20b444d84811a29353667d80949a77024c0c34d2f9cae2c2a67dc7cb1a8d3076381813305b529561bd8a5505a9286e039817490071f2c6a642738d121e9a04ac273012a394c6a5837f0dfa0cac32387a90ade16c49a2880310ff0c643c748038dfa0dfc3d4856f268a0ebc35d86bd015e191c34f8dd2862f1af435d8dee812b09cc1958095062e0a8469d86fd06fe200c4ab82d905ae04446b28a1b1622307469783670b36062441688510c8e1ea434486350b6233ec04d934d10fe2f526b2c73924b21ea269dcd5118360eac4b6873905120e3469d830102a22dfc0618bc59c0620e442c82650d621c5218bc273062e394c50ac6fd124d0c5e6cd82731ca61bf41bf831718ee2c4460e8a1517aa026432387a90d1237ec1224a1585122c441b386fd20be33ec21587d79026386218bce5304e6191c6b281ba85870b6c16c863506962f14354427385860a84139831d02560df416a80951a9216d40cb80bb25a90b0e6a58e5304e604ac0d78095142a1f5c16183169b6b1eec2e88754862f36d45bd8e5f062e1fe45e74e5f9b6a21cc4198e5d9a263452161c3af124e4b541be85b5032e05f40c28dc317c6090c26f82c31cba0a4418b90dc9cbb35842638d14946f031471a4a159a8e305c18b82730256394c0d7837d0b6a065c51b8297142928de729827325aa04ac0d7837d0b6a065c1218317182e285650a8b7b0186397406d8a369cbb3f64034924e86670ccc12e4a3781861d947c58fe284e702543eb8a371cba35246a582a106fe06ec1d3817f02a20d7c13982f09cbb28dc04a87d71ca6352c150837f03760eac0bf80bd20b20d7c34281129cb3305c69c8b7b19ee380c675d2a7085528de04a8a371a92396458588bf05220c0c6754d07a2a647da675c36718e233ac7274a37862e025472c8d4916160d9c6838c71146e0e2c52f4c378d7a197461b4bc7822204cc0c481870b3602645e34a37909a204c1bf8d07179e2c2c7278099048a1c240998a369cb30a4418b8b0b06f6394c2468e5786ce31c467b838b250610aa729c0951a91393e5e787f51a5909162d885ad048928de3d682db0d1228da57bc3b10baa49bc57b8c369c57026c8a04d4f89d64dca3ebc7970f2a3542122c367160610ac3fa8bb881f70d9c21540959a9e091407d817d06fa04ac04a82a112ae0b5431c83a705421e748fd8c65015e285c3cb87150d7a344204ac0fb02560df43eb8d070f3a0ab404a8bcf18e2335c1c58d15099606bc5bd8d13018a20d441c8899102221e407c8e2b19ed38ee1c78d12823f0554205853e8237047c002811a9c330c2c52f4a0f8ae2160425248c7844e070c16d47d7848a1e74156837b012a47ec6328cd70f2e0ebc68a84cb01f605f409581af118e370c5bd8c7119ee03142308a0f26a234e207dc79d055a025466b824523f6345426584e106d21f5c638829100f20e2c18580fb1e8a02fc0b382f1037521fe43f81ba99d70e2c9414a2f88f243fa3ebc7d7037524062b792b2848b1e7412291fa90ff05fc1d4815106021cf43f7c79b04120d7a249c37b039a1c0416b43fd8b9233aa07dc30b00f20ee43f780fa829f053c43f4245942a0ff41228c65182e2f3c39c8715040641643588b7b16c62402122c3fd142a0da46cd8493182e31c45bd8bcf16c605ec10182451bfe04ac51788571c3128be1be8791109a1f7c517829d1c7633da122c82710aa0912249c3fd092602f26ffcbcf15062c2a1fece4f1bfe2d8c50a8dff07fa0a844b68c650e2a305c5bd8d390d62380c41c885904c9370e0588dc29c9f393c06d8b630f3a0ab404a84e1142a335c68a84cb05323f72727ce4f182e031c68a4e4f982e28546cd83691c9e0ee41858c709c9f366c50a887320b231c438b8df09c9b05b416d4e498de60b6271fc1cd0e020b6a6ffc37b054237fa71dc2d50b66070c99381969c6b455c41c4e319c460fec2b5852e9c57024c6e14e279c06482c6864c7398e62e7a711c4cb07f612e26f8c86510aa0c2c6f84e1f89d6498270dc399034538661c980c304b90bae0c082a317c5034e12e833d05d5034606980d09c2f072c09782da9c274ccc7ec4e0f82ce06b2705ca83104e381e42a825c9c07030c1cc8b9494cf054453381e49bff0eac3cb817f02a20d7c178820700d203626fdd34d1bef21444164df3817e0bc2639ca8315b50c5e18b830b18e537c6173833d04b937b603281749bb70f8c9aa4dd78d9a1d7c2734dcba1c21e7c8714d4580da0792637c70b05b12f0606c82f09147228c34a4bab905a026c44d8480966716ac6a248798b3a1a3c5e04095812a31921fec38d071e2cca04ac09523f60ff443c4af7a196469c533c06905e128561448c1690f31c546cd80bd06d2305c5bd8c710512030c50a87371a72170c43c4a158e2a31c405e8b7b0f7216dc43cc1a3106621cc3f1c30b07710f7e2fe83de87fb47ec6228dd1012a0ff430187e287fb) (q (ReplayFast.packedGroup 6 0xb6a116c1cd012a0dfc37e87a90b622b8c3238689117e3ecc7828b0b06e22c0c413882d10662144116833907ff2dec2e483fea32716ac25285810a2d438e8718d14a0c7418c01f82d4a31b105c2844d0d872a4d142e88d0ca00f181c33540959a92463404a900716de35348fd518d836202528c5c17f0f2e207c05e4caf9b1a1e7c6c240959d1e06d417f8095200e32bc8fe8797231615fc1379200a3170dd415091bc995f0bfc04a900722f62dec0e68d4b073a32ba8bdc26f0e2945d61c583b8a00f3a3c0da81b11a9207345bd8c71200e37fa8abc62f0c560b6a8a7cd4b072a32ba7eac0c51a2937468fe8d489a1b3f345638d0c995f17246ff92a707fd2e9e148828d174d02568a78fd5055a02546e88caea29f0c9c7ea51478c1618143aa513b87c6467287fc28d17a5438e2658cd6a19719743aa41df83be0092864c5d10f81430693f82e4a14f033c13d506385aa20540ea501d80be48f2804c6350d4d401e41388331fc73f3468a4fdf80da3e3a7eace8f05fe3f3e1ba91ae9f9b0e546894fc781322c2a68bc7991a2d3ece1468bce9f1f09ec73ac65903cd39be7278b0a97730dfc9664b6f96de32aa57cc5ab23992b8e57c8ac901362ee2568c7c715c5200e56888029abb357473a80e101d23e526f9c5b502fa4b5475c867d017935462d891f90d2e3ae257cc09915f12f5609c8df28fb31b7c3ec48039aa2200c6574ad19cde2b42463cbd50f8e2e9a17fc8c7064e025418e82fe9f1718d416b4f09a6821202658c3ab2619205616a863905b10f6604e868f09a20f6440a80fc918f231c04a88c719552b465688cb09cdf1f1c7374baf898e2eba19fc83b067d3c0e48787b29def1ac498a48c7836a2c2c0e68c17118e0dfc78488bf0f4e1ea434485b1179e0dc404c828304062c0c6cdcdf70459231e5858d9b118d382e04c8203044d231e4638caa978f1ce418048c78362073460b8ef7178e0e947848f050406231c7058b7f1cc3030c7304e0b9c162dea5e3cc1703623c0a463c09906e20734413884b178e231a784cf091d1d3e0e7628caa9eef0e6c06393429ee316ac24e4f6d8ba6056c0d64f3b8cb61d42784c1b11e123c1460b8f3b16f60e9410182830e120dd40618e611616212c413837101322c0c116868923f139861cc883310aa068c13185b71cc13cee60b8709039a2e045bd8b0b1a960ff441a88131c9d2c0e1b887f516053cde7bb865d0ea13c260d88f0516f6305c7848d489e232c2c54188271066389a784c1cd1dee2c2c705c3990186080c7054f05839a2f3a781c1cd1a923bfe5e78b8116f62c2c541882710663bee1fe8d4a9def0a0c5e74eef9bee089a12ec83910b20972483c831120d3bae1d283c49dcf35a47714bbd81322ef2771cf1b1fb207c47e44b8187320e6c5c04edf97a602645874edba54e29fa76bc56f0a213b4e2c185750a213b36416885104553b2623c8fce98ef31d46398c771682209c1cd883307f92e36143828d17193b1667d8d4a969719345a54ec1898e031c07c4ebd852232aa469c8d911a53ae63ca9059017a175432a8d069c27030c70941cd839a3a3a75ad13b0789073619381cc95df0fdc2018047049907361bd81cd0d830e8414983c4866b182430686be8667196436041cd83622dec19981cd06f6123475a8c17117e06d463890bb02f62c2c6968cf71cb234e419a8e030b8613945778d149d6b0ccc1d282e11cad32b61bd87070d3e1e9a199cb7b195a06d460b8d4b01860e641fe88351072204c42c81cd06f6123413e8b0b19ee0ccc2154cad995a0dec1e2839f18e132b61708cac9d63193c95e87509d5b0a1c60b4ea98a7e018c8d143bb86e610aa0e6c1cd07760e841d791fa91930dcc4644e9b81b646fa1ddcd9b195607341dd81cd073e3a6c1d18cad83c64ccc6b4865316f6305c061828719593a8e27887310de613a274dc3bd03993a5e2e893449cff02f41388d869af70dec0958dc2839b366c0e68caa97e716142bf853a839b0c9c0e682931cfd0bfe5f9828705fd073674b81cd1af6352274bc3270399241e48387a09d273cf43cf8f3a839b0734747cd9b195507360e68e7f86f60f1273acf1b1ee203bc7ee4e6b9bd235c40fc8d80992b3c6c64a8fd89bd335b473281fd1ce9357678d8f1101ca3cda656cf1b1c2632560fe8fde9697193c3e048eb902617da17fcbf31f1607849998c5500da0cac6568d65194a1c7417f8b4b018604fc7e342ff97e631541c98af7192a32c20e6d2d11a920dec58f8e83054239ac17f83010cba079400e806900c637a439c88eb039a39ea475cd5d0f2e0a841bd87ef06be2f3411888eb0c6e2d8c731807908b2335a731cf191e3a07cc7924de985420dec73f8de90cd607360e6862b05ad37a673f82a106f6398c3be87ef004e305c5bd879f018637a273fc2a106f635743f791fd1cc70a847314d5d982e2dec0618a311ab90bfe7418d4900da0bfc8ee8905103a39fa745c65d00d20792743c80b04ea0bc2741cd4903c649bc4f186530f7639fe3c691fc9cf719ac912864f0f7539de228867089eb13d42c54bbd8bee2ef407a4e738e2e1e22735c1b1053132567358c949cdf1f0c6564e6b8d661714390914f0f65398e249873c9cc31ac48d44e5f89ea4dca72bd26f13c61eea729c06311d1386613d86591bdf018c0f34d9b876a025218bc3af062d) (ReplayFast.packedGroup 6 0x47ec82c8c37017a1cbc35d8cab07162c446978dd3158e1a8469686ff1b952c46409887506c20ee465549079d7a21de0f0809506ee0f0448381e107820ddc04a887715a62b6c564830715a30a340e2909121aa4c3c6e5487783c20ddc43b8ad103c20ddc7d94877812a2e5c5418827106621da571c6531b3921de04a8c2503622cec7e68c38903f21dc1dc4803903e200c0dd49418dfe1e3a401c0951282200a40fc1e1012a0ddc1e0881f120f311c63a8307120d207e0d881e106820ddc5c68ae317ce2e7c639881f1682080c730882695c7395c5714ac786da166c08b8188920f311c87f8bd31dbe231e0e28f930e1e4242442cfe316f50e8e1ca8ac683c3352404a8c2b0ec606ec1d181e118aa2e9c5888149110a2e9c04a88c7038a241c04c8c0d0f3e30ba588cdcb261e2c446224c55812a30ac0dd83a303c231548fd8149875a462c05e905904e21b5c17881490555315610283ad02fe02543b18ebd1cca372c5b7835f23f602f482c86bb0e5e0aac0118015003610647c786a10c6a491c1264c2b98563522624c64f0eb130be7d0870f215930ae1d183a1078a0a4c13e85eb15a331c45858ad10f3e2f3c0e28c0d81323b3454143a3874606ec0f08802910b02544424b21809a1f82401c9e303c6194c57b878710050e8e1d18d48960720ac43182b8874731c40f08b031d5a2c841d14bc1827e170c174927f03410e8e1e283a3182e384c5bd4b21877a278c0f18e570ca61e1c8fe4b03860e17aa0f0cc7103c22c0a588d091161b07145e74b039a921b745814ad186de0c1c14f8ad0960717ac1b78307053e2c2c568cad1179d2b8e8a78b7a95a30714541932f1055207e63b8be683c307840dd881f012a1d8c75e8ad123f60eb48c585d5017a406c084827103592b461d6820502fe122c732863106be1b4c082901b021a042438980150036392c7c78175049a020489d92469283278c0f186530c0e17f43c6870c920f2b44588488598921f1c615481f83c2207c72b91fa903f07840dd83b123f51d8e3b18c25062231523b1c307061630aa0f0c6c103c11bb68b782bc8dd3007c00d8bc083c3078474145eb812a3112169c6ff0c21078636e8095069a0e8c1de848b0d120b4c2358d4903c209340498d61092f16841b989070bed07860f08e4a8917094c12782ff808a392a169c2d303c300440f042d3812a392c12692471d5a2d8c77342c387aa0f3c28742578dda17ac374422986ca08a2116c6bb185d02567478327012907363ba8f9a81eb0b6402482d6812b0bfc1d0809506fe1e5407a83c5039a0a8411641cd85fe0e8404a837f01ea0f1445f81b50362073412b82a50ec6122c3d482d30ade16c490082c309be0c6409784970f1e117487191331a8d122e5bd82ff012a1d8c37e8707103e122c63881cd05fe025445f8d0d1f4620d240fc3a10c1a181435d8db511091d8e17f809506fe1e9c99b87070ade480435d848b8d7a374a12bc0950f2a0dfc17f83a101ea0f14116c257045a4cda12bc3a10ade15dc40f92008433008400b80b281eb03d410c82ff012a0dfc1d082a10f2a0f14116c689004e46f2111c5c9073a068210cc09501ea0bfc1bf82a107421e541e293370aee46f207acd4b012a0dfc0da822d01ea08648fc879d230e3f1c0e680950f3a06c4116837f036a03d410c91f9230e1a2434e82ff07420f1445f8fb30446095c245822b10a64514737448b83ea4b747cd4257812a22fc0e68941017631c41cb848b01d2095a245c00303ea4b74887425796f63b6c7374223845a31c41878d468433352c0e68ae30172025445f8fb3179e0864344848b04ae182c11142578d52095c31a8f9b03ea3e1a245cb0d1e0a2c0a10cc1cd01722b8c5e782ff074202541bf83c5117e1e543d393370aee122c7ce8c71072e46f40e68ae30172367c3c9829d058e08647c3448b839a2b8c05c8095117e3ecc5868371160646544168851091608040f88226891702541bf87950f4e1c1c37b81cd1f660d7c163848b017e03e4606830f18e1122e26f92dd03be03a46068f370ec63dd20efc1f1000503d66a581b5012a0dfc3ce8f9f23f2461c7e3809506fe3e7c2d887a923f20bfc45f822d039a3ecc0da81b109162c84789816d20c63df41a982a31ab23e6487181df017e03d45854d5989c211342288f971f361dd44dc4b21891602541bf8f9f23f21a7417f83a1078a08b40da8941093622c496e84532582438c7a2448b839a02540d8822d1f3e0dfc8fc85b10f520bfc1d083c5117e3ecc0da8795161a03d405f8b211ab20d4c151919501fa130c87181df8d2e1a7445892dd08a60f3c24583e726d246fc0ef4d59a0c635648de506382da418a590c095036a08b47cf837f23f21a7417f83a1078a250405d849b164146564078fa3902639ba590c8b125ba114c96090e3000607cc7b140f581ea2034407883310262c8453fc39d14fd3e7e17f83a1012a0dfc1e288bf045a07340da80b915c62f3c8ca8f1302da418c7cf82d30f4d3e7e152829d18e20e5c0e68ae30172367c3c980950e0e0b1c7c382191f3a1aa4111c6050ea23e8c3d8867d1f3d086611182190466209c7375195839a08b40da8ae3179e025445f8fb303622c34581882d102203f407a8c0d061e319a586cadb061e2c32116c1b5036208b2782c82d10a207c4115422d845a352a169c16d05a6)))) (q (q (ReplayFast.packedGroup 6 0xc1c14f8bc09097071412293370d1209cc7d981b1013208ac4258833110a31c2139c201074a09141bc827317030c841e24ad18c621b4c903871084e7080414a827304de2072139c2730529285e0628fca9213391c7c380b90b62341a139c095188a080439c82451f6609ca084c10910a5091612281bb040202f448481e103d2361a484c2451ac20802429c6d70555213e14f8763872a2f02122c24106060cb47d980951a922c2c6228bcf048a2c346a38373013220b441586e110a2218c40b45c58b8a031c709448d86da166c89443ff8b5a143a1fec703065d08061008d4a85770e046e14201812a0804622422987420a4c6864201845208041da829107220d8c76291fb07062b0c1888d2d077221cc43a883310262b1c1ff8b0a8573030c3ae4201995606d4114837716160db415d848d19ee10ac413883312121d8c10081b116f60e745bd8a7f017e17246a3822906ee0ff460b83a109060f1435883210f661c6c638420186da08a41bb848d19ee10ac4158863105a226c413859f013605e43c98e83158631c4696829f060e0e5c08b8233057208040e1824f0d1231da3b1cb0b06da08a41bb82bb091a33dc215882d1022026c13e8293182e3b0468a42bb98ea3742114c09504523112122cdff1a9108a63b1836307220ed47d98ec523f62f3c0e28311077221d4409884d10c2091449392d50dba1a2415d833d045109165e78b0b1cde026412286fb170208aa404d0d5261e1e9a3b1c763036a32aa3b1c0950ec62b446228dd11f063ecc1398c71053e0c1c1bc8b0b179e0db404c81c51c9e34b42d693370f521a2436e822b109e0aea139c3791616351c5e7836d01320c540e2885319ee2024416882b10a2218c40b822b0dba09ca429cbcf038a2c2c04c8a1706f216c48fc86970f521a241158853228a39bc0ee92069c9f0db408b8b030fe931d61968240981b137c0014ad19f6602545858c4519562f3c1b681c518ea35245688dff18e23034415829f060e1e7c9974c75979e026404a8c4506da0de45618d2d1c9e045c416882b10a2218c11582270d120cf463a4ad1864609023b1c7631f063ecc3c98095161631145e78c1707362b440d88b7a8ec73ecc3b14e8386f230de1cf8c369ccb0a7c3764763812a2c2c6228cab179e305c1b6876310a645146ff8e6f1a9239861bc8ac287ff06bc1ff4e5d8e6213c429c46d58cb61b5272cc8351c4f080c1b587de9c271acc6174ceb99d6344a5c5c383171532261828d82943328646448e0b87060d7a363c3050d8d35662d584a51ab2128a703c6370e21378631a86a48ddb0db43764dcb817e2f4a376c6ed158d36d634c869f179934be0bf8d2f22fd036600f801b01b1367e39b92789ac335345b74d5987c61382697c6991d712d061b68ac722de2d02686c32d0789122e1c186a30916417a64fc29f0575325637084969913183c01182aa98ef34542408cf695a71b4c5694c758f4e31ce36e82be828f1a2436e87a08287051c004814298ab204c5634c4787061232414c829158d30e639f878c986f0c8c1e24ac38b5a2b0a617c461098e12f2376c1170dd930ae1538300984b10645d3c5b1174d306e37d878897cf02f41388bd382a20bc25e8c59f09012f163449336977b0de43d44ba78d3a1be43d241918b6247e43d486970d3a0642568c09904062b4441a8efa973f19443084b9786860c025c6c6fb0f492e0634487a496ff004406c4b0f87523db2569c5ad0e212b461b88179102621343ef8187055f0abc1134ac987161fe2109c827105608cc4318212848306c412048c78c5e075a1e0c6f1242509061208d4884cb0ce411342418482099413e8293179e17ac0e28b0b150620b44288827106602641b98b0e84cb09040f0839f012a0f141a1837704ca2b247d98bcf188a0264463426596163ecc0f0809515a22b4c1e0807304ca2dfc62283151a8d2dfe13c871484cb099477143c1812a2ef41e087390e2a0c0413c81671e352c3e11383391cba2dea569cfd516f52b465bd8fd5179e2a0c413883314fe352a564cad3078a0ddc5688ac8935700fc0eb4721a54e29fa1e0cb97062a2f42132d0c3192909060d88d491616078475682410bd60a543908c171356099485d85a106de0f0404a8b7b16c634e472c8d470732380c37088351072204c430890310b217dc56387a1012634b434485ab01b63fb458786b104c6080419e825503860aea587d201103a15ec92884a484cb42ec75687150d622d8c5bd8e2710722164130c265067209824d5c31521763ab45bd8b631a72351c1cc8bc48e431c8460b49078e7e055c58f853e8e432e047568b7b1a960ff441c88590e423452120c1b11d5a078404a8241120e311c60d8b0f17a62dfc1b687630406030c1cc8e071095241e60b8eff21762dec7888bce90ef18bc128481f83e23f4a401d13b0b02483a3b1c1c51c1509060f0839f231d07866a48c71161607844018877012a1d8c48382410bd50e1e2708002848302541c3824106920d1c1a18341251209f40dd836116de47ec82c80bd0e2e09c435d8de105e204e45c683bb158e26ac1c586c7903e1b1a4d5c9ab1912327c20c83eb0dfe464a5c6c717053e209c415886510c61b1c4d584191682327c37f878f0c5a14525a0c11726752c4637f86f10459241e2f581e110ee06ec4018907161602543b18b6f070e) (q (ReplayFast.packedGroup 6 0x133e2678003222207c47b24a8f951e1cdc7278ccf0a963492727c4e11c9e15149114a8f951e1882727d13509f64482267ce4f1512133c5484e4f89aa134c6604a8f8f8a154466f46218f8a34d22f5c6670c5e188454781b9012e17ac54fc1c509c24c02547c1b90c5a1df4314862f0cce29ac04b8e4f09c62a3a04bc09715512a3e54781c526012a3e5dd8bb114a6134c03c8f6494d718b43be8a3382da1452310c77d0cce18a43168a6d186201e43108515037205b46188a6d188a13542708f648c4330fc0dc81ed8cce30c42a88c44803f398c0f681b9036a05b400f82f726b917ae5d883d98aa22f2217bcd4b05ed007e28a81ed00e6007c73184e3017228cc31083d9260207ac2f543d994da30cc5cc8c31187e0a341ec401f86ea007c1e24621a20644443108f9c83db29ac54790e103da42aa547c1f703e2426a535cf2f1e8e07ac7494a518b56143a01ec4fb09fa414c01e92989467025c54f8a6b14662a3c96b8a509d0f018c0f24e7f91ca39be39f88b09cd713ec8d24e6386ee3ad2727c5ab0a1e16042708f709c8f169494285e49c370de43d34e138b4645326ffc8c9254e06826f9c2a1063a0cba612cb3b20b21a5c6124de98b2a28d26f2c3af0f753746328840c9b871a5c1654da18bae4a32583c36d0311207e40f8b0699f71f3467d442380b6108a533c38314cd30661ca8c18972708345c948938b6a224a40bc36b102d14ae1ce852a81231d84048480786e2201a093c3e9024e00926cec3710315361e0ab92a897cf072c5f34c1d8656307254ac123152935fe2de85bf148535860618e1a81c7357407380e301d63c526a8c0f301e23c3a6a5c019002202ca6a3c65f0c2134b602383f2982f126c60b4d15901614e216ec2dd07e12e461bf87ac816f0a241478b90803f0d2c1a082d6802b007c00a80b6995316d43d64c95992a37a209ac37d0269013e0e5804e824f13bc0934c9d8b2a238a64ace6b03ee07ec74a4c778b22163c6424b798c6a1ab254ac4f315292dce315862f05ad0b7602682dc96db2dcc2a6855316d92dce5b9854516f131d61b8828b100d13d61bf93690f590a8e1518357054a13d2093c2a3024d2a561518a94945f28bc888467b808619ea637c813128d319e31983ee982f18cc6bf4be7825e013a5c6c065171300fc0404a5b8f2e0a8498342dd86f6011c02582dc948f2e346548553193929165228a4717120a3452d4a45852229125efc39305cd2f062a68b24971b15342a28ca296ff20546374a45850a0a2c5224a47850e09fc5234b7d958e2dee95383a296c7006c008813685a71bc41694b3b8b5a2e32109c179022e084c563410982fe04240d64b0b924e4b2c96a4aff8c621aa2568c577178a009a50cc5ad240e1ea24b4c11716062b1a371c6e30dd9080604a8201012e3af46558b7b188a34541b18311071e360c68942ed85da0d7a4a4c6290c621e1a3dac4f310a51b4e31c870c8d8f16bc4b4410982120d7a04bc1b5012d0bee1c28df285df0364429410985f60422122c38b0d8d025e04b81bb0403080482c8e870179078672581d70c6a1e9a0a4c01316fd025e0a48095048a08043cb83a506ee0f140f0879d03620cb419081691cae081417780970f7a1eec2b7857f0d7a1aec3d4933706be286456842ef840a1e743cb824f049a1a2434f8699214e009c35e835f1432184436b86d30f7a15bc3d441e1829208041d2824506ee0f1404a879703c206c419081691292395c10280970f7a15fc1af87b51f1e006c00882ee8f6b1ed48b2863503ae285e009801101ad1ed6022923d03ae006c30082aa812f08141bb83a50f2e36842418f8f0f6a1954458801b0022214c0eb835f0c02161404b4949829208041d2824506ee0f1419081e1012a2524102824f049a1a240498d491616311464a8d469293395c10042418fde044a0f0c14904020e9412283771a190526100814903c22bfc14c41e1878605260f082450402252411c823d04820a640a481ba848302541d28241266e1e9c2b785ad0c721d5c3de4949942e06ec10083a504822cec3de87bb0ade252259dc201074a09141498e5704020914120874903c2285c1498273012a0794031806916c6207c5be83151676030c5ef481f9cc607f440f4b6396c62c1e7e58feb03ea398a50bc245040206c414c814997ce05220f0c201142e0a640f08aff9cfe06ea56dd1f30c723bca0f0c201142e078482c81ba83c3080450b8299048a1ce40dd8149812a07841c18148942f0f0c1008245074a090450b8ab98526395a533c69f0df21e9a50bc2010e721c5492c894993764cda484c0d1022517ae15982b1205d091612281bb0bd6080482c80bd0caa0ec40f38d9d1bc917ae12281bb040241643a480bd02a2299c13c82f084d305fc6a8424584020e941228379012a3ecc4048269078a0cb41398d4710962f3c0e285ea90971dd484c4273874a0de473d862b0c521e9a134c3c3179e080414a83a5048a0de43cb85eb04e61eec3de82690ade15fc99b87a910960d7c31886d3129208b2139c1b104e6080414a85eb038a0254122837910120e9438b8b0723521aec138890915722b6c57f8307142d242610083a50e2e06c413985eb160e46a432a81c5012a09141bc88090f2e026442589090b620c1c05c8c671edd2c1e10085d10ade09cc0d8884b15722c1c56d8885872a) (ReplayFast.packedGroup 6 0x8ec9264e4d8f36161c1ae857d0aea3afc75383d10da900a60148615270136b623c921e97c71e6c3ca8be299af1e6c655c79702312f8e11e9008961b2c346ba84291d4d2c3620d84351af129ae3b3877b1d4128ce0b38e32910f1e6c3cc83cf0c76184230ec61d09f611cc1ed486b8c32185c75d485f827a136c20147e9913a20c44a347298a4a192c39442c5858a41722f5c77d24a5148e529828b14f514262e4839b24161acc41d8f02862f1e5c18b44e38ce2007c327866c89ab0dfc2d392cc89270e943de446f805e187c1f042ff859e0bfa174c6790a4e17cc2ae86eb247e22d2173c37b17c61fbc36142bd88ca128a15bc23b094d07b6293855c839308ec6d641c788a219b20cac47900664e2c435418d8006444c04bc2b7206500e601c81c8807b084414d401f803e18b4314862f0cce1e043be8195012e063401e8c7f0616317439c81bf8f8e337a01ec77d0c5218b43c086670c5e007c0ca8097038e06fc0c68e4d007a42dc0f88f50838f1e04317877d037e0b6c33386290c5a007c0ca8097038e106c21a84fb02da3d7c7b58e6f14d5071e3be87810cce18bc314862d003e065404b81bf031a071c60e830b18d61ce43e38d34838f3074650418d83da1df43c086290c5a199c317801f032a025c73181bf0e2e31fc0e38ccf09aa1f1c66b8e9319be17ac9ab8af1071613942cc836905b60444156861309f644548568039031a33042848e47110e457454484c30fd206cc0e4916111c506360bc87910d1e11bc23c8bb1031a124c413829d10ca21bc29182e883db1df43c0862d1d6a2c320e3c62f183a06fe3be87810cce18bc314862d003e065404b81bf185a07b40e38667037e3ad461841ed8616309c39c87c7189d071e33381bf1d1e30c20dfc77d0f02199c31786290c5a007c0ca80970c261c5c1b781bf18fe0c440e38ccf0dca441427e87c719be1ce462e838b053e0af442f886505cd071e188875b09ee07b488290ad038e1f4c86683e083db1e7c0f683110eb642ac3e981c71cd506fe3be87810cce18bc314862d003e065404b84e30a2a3ae40df81ed19563ab4159843514663cba655c7810c5e18a4316877d0cce007c0ca879f012d07b672782b30f3e42da0dfc515037e0c1c62b873f03da449c0b6803c83db145421a816d14d63daa0dfc1ed19564414645841b086a16ac7b8910b1e9206fc2524eb98efa1e043168311161a0c4475ac77d0f0218a4333862f0c5a007c0ca80970c9e1e7c881841b086a44248a88f469d5b10d40b68f469d1f18b43c0877d161b441420d84351d1d138e3be87810cce18bc314862d003e065404b864f161a138c65086e51d5a0c1c62b873f0a8e329a756c41b086a442c8a88eac89c71df43c086290c5a007c333862f032a025c5868311083610d4747879f22123d1c3e390650e6e138a747c77d0f02199c327910b22a23d22586cb0d19420c44731d1051c9f1e7c8814caba22a4414216841b086a11e4889910b1e9206fc7d04b0d8dca44142a38311060e329c39f8c56832b4b543238b3b14ce1e9c5d387a50b4e06546558c7f07b31544650419587b22bc46188ccf176233041888117038a027c80c81951f0d0f661ec831106163114613873910531f3462743d990520e2c72783d9161a154461f4e4fa15a428c27d8b05179231d46764b0d961a3112414c82918d6154463848298e7e239474783d91882152c62243d9838a0f645864097803e18b431786670f021df43278cb519ba20a404b8d33183a31341888e4f18f61cfc5588079081a398a727c31119ba0b8472788b11cc5393e4588e4e812f33742a38d3f0e7e31ec18580971d5b3d0427d8f4890531df43c086670c5a007c65a8cdd146634cc2a885471a9234fc39f8c7b07160c2c5588291036e05b458a915706ce313441483b8812f01e4558401f803e1df43148e1b0cce33743178eb51d5a34fc39f8c7b060e313460e81b91a66154404b4eb5803e1df43148e1b0cce337432787810c5a2ac403c8ead1a7e1cfc45881e700c6398a756c54b03723522747d0a308364292731cf4108363d0a267c1110a29007e00f8e630aa2133a731c667003e06e404b84d58a8a1f14749403d8f3e3d5485c81f12209007e00f862d0c5e199c3be803d09aa14540888c1d036a06e404b85931cc630c4578836f031220ac4318e8e9d27337c39b8cd49d1f0dbc3cf87c519be1ce49628c5c9cc706e404b854b1cc601e455287370f8a2aca731c80b14d61cfc275850f0ade22c429d4e4f886a10a487e81f1216129ae3cf8f55083623947af45eb8e72317226acccf0372025c2a58d250e6e188201ec03d099f06e404b41ed8b0215cc287403d803e18a431786670f021df4726803d036a29ac61f81ed0526398a0f6cb0515422f2417b81c501321e7c7c8403d8cce01cc0d88a6b18262a8414384d4803f18b4314862f0cce1e043be801f04fa17ac14984cf00e606c453581b9012e1354267877d0cce18a431681ed007a449a26acccf18262a845b884d50732030c2df875c83db1df43c0862f099e393437281ec89c7313c3728d34899f1df43c086670c5e18a4316801f0bd60a4c1bb80270c9e202c4f181e505f20e7c16b81b9036a05d404b8b63099e16ac287935d0b064a22267c4e3099d17ae0dc85ea951f172c8e845eb8bd61df431786670c5218b404b8c1d151d))) (q (ReplayFast.packedGroup 6 0x222e0fd81c11d0100a62c185750a1e028c18083f908b22e24014888b1b1a07ec740488b911622f66c281fb1cf100a6322830100523c040e08d8480530c04014488b8f2a1ca627d879f19a500a62c185750a1e028c1fc845917121e543fd80291b1a13ec6578cd280532e243948f07134e2344467917d243a00a40a08dbd11f237aa394c64503811b8664a8d7117c60ba437081c11d3d1b865c485870aea18e441f86cb1da637e425286e11b45188e32280a307f20c0422c8b890b0e15d418181fd03f21dec64a8d750d6a2f8c3118639107e1b2c7698d63094a356c370c4fd08f232f2311cd7506060fe422c85750b06143c6c684fb0cf233446b3880b0f150c060518b89007e0c0431c883f1b7647d40ea875b0c461ca430c86e11bf207e46fa8be3257208ec7068e111b32269c0198ec88e532e240518301107e18e46dd91f50c4619143ad8e8912ae07e473492b91d6e269c467921d049605047128dd504da470a370cb8901460c0441f86391b76188c322875b0c324c6c43846238eb63abc70484fd02ce38cc29386790bce42a218fc52522e222a2180c0a3171215d42c1850f06023abc77a831f14663a543b986230a4e42a40b68e08863f13ec31183f9171215f43ca858302e2382447f8883103646dc0b5853b1c66149c98888b70dc234a2180cb890c8a21ac18f8ebb0e52092c71e816b063e2e24322886b1d761ca41258e3d1d3e07e43bd8e8110162f8c95c8f0106023c1a394cb89111622448be88d511fe38540b88e9f03f21dec7408be325723c044d38f06863f1dbc43586450b0615d428780a31712363c18f824b111e22f450184fb09fe3afc6fe86cd0e520b841718def1d1217f42374a038a4e15f41fc85830a721e14693431f8afa0fe42c185750a1e21ac6c785390ede028c18f816b1c8214943c287951a86349c37284fb09fe310c1668dfc863f15f41fc85830aea143c4358d8f0a721dbc0518b890f160c7c0fc8a0317c64ae46ca8e73112223544d38d68863f15f41fc85830a723a8418f8e889407280c7424d9581461e2c2be83f90b0614e43b785750a1e2f8c95c8e73060235a67858eb7063f149418f430190d600fc5c4834906ae269c0a0867711a2235c180816305b2075c0e885fd042208ec3ed86951b2a11e46ea430186a20d5c1808dc704da35a26c7c645171223ec32e880b1b1e092c71081f91c3a4ae43ed8e390282371a6c7c76f0c8a2e2444888d50cc5255e7448eb303f23b123a8c95701711b9e3cc87970cba0bcc3a84437a6364b7a003c6190d9a1d7c33188d122fa48fc21b83e107b61b9c0038d848ff71e6c3cb833384de0cca35acd8517c635b2237c0491f110ba674c81fd1b09028e8e48d8f01461ad4174862f1b76280c5c485252486222c447917d236e07dc2378761096a1fec74480c91bf911be35a80a323921c5c6c782e90c5e36ec50181f72486222c8be8b891d763a7c23780c91dcf13f470a446f805e11bc1ee8e7308d63ad2501c5830aea143c2be83f90e2e14e47348ee71d010c7e27d8d2685d318bc3cd87990cca18442be83f90b061c5c9cb40a39b1e472435a862f17121e6c3cc8a030cca18440518017118e0ba47348ebf0f0207dc74442e9855a1d6c18f877d0f02202c77981f71d020ba470e4ef39d3e3884174c62309f60ba218fce8503ce0c7c0fb8ea09407280c1fc87990afa1e5c2c188f71d7d280e31792290b0615d43178dbb0a1e3c3427d86530f361e64308876d1405363e3178d8f25b939ce2c185750a1e15f41fc85391e023acc773800e9b771e643ca883f1da61c2a6c7c1c917c64724317879b0f321994308801703aa231c11d83f90afa160c49a89d71b1e14e450585251d7e003c23c8dc09b1f0cac3ca8a2306ae1df44ab894d013636dc3cf8dbc8d6b3b7c7398be301761e6c3cb8d5b23924e746b6862f17121e6c1ad879906a2362435a8d5f1de618443358d8f002e36ec463831f1ae235b41a48c3701a93bce1fc857d0f2e160c332864f1b2214e40294e739dbe39cc6c24edf88a24722739c62f07f215f42ba85831aea187c76f8d8d1ce619ac327850f0a723644773c4fb0ec214946934e739b1a35d4317879b0f3215d43ca85831ce6364432786110a1e32bc27d8a069ce736346ba8b890d9a3b9c6b180c91ce53b9e3ad8d8d25be140444188ed195e1b9a76fcd750c5e2e243cc8795107e358c769870b0eb61df46c8852521513ad63cd87950d4907262c3857517c607242524b8997123ad420b8edf027a2c3224ec5870aea127c05d849c9dbf3b9c76f80490266231a773cedf082e19c45c48eb50fca2c8458647e58aea160c3f24edf9dbe2e2475a8d8108523b1a76fcb891d6a10f42138d789d7b3b3484b4b8980c6105c5c44eb5882e3ad45c68ebc9db70d6c1a481d103ae18d41294ecd8b0e15d409d82b709453ad621e8b9f1d6a3ae475747698eb61da43af8e890da63aea762cbe31cd13af675a8d751d7318ec3454eb588662e7c21a8d81082e2e325cfc62f173d0596261865f00e205926a3c02f24311a2e3cd879907a2351a003c68b000e4b3a756c7990f2e19743a74e938f321e5c79d4e8f883a4b7a369c7990f2a1b4a124c79b0f2a003c6e08249201139be3b78eba886f186421b92b09cd73b443af8ed49cc71f2c5fa46d3859e1b4a5cfc79b0f320f445cf4e4f808a) (q (ReplayFast.packedGroup 6 0x188c746877b134e23448be923f060221c46d58e01047620fc3878ed1055a13ec9704623801e00a45c491f5001a3b442a1d17d0ede23444d3400b81aa002c0a0854303f635d22fdc57d0b06293a2a1c0d50016003c30a8689171206542a181fb1ab60bfc6c683c70c822e2427d80071caa36422a1c27d0cc2325226cc259163d00360148ea7171247d476892df02e23802005c029001e2e2430a8ea7078e19dc2be85750f2e160c0fc81fb1d1a35e447d91f502d63b547688e290a86143c3af86cd0a5213ec695800b13ee1c7c006400f80522e240078ea71d9618d45f18e6d09b23b1c2fd8d79007e075c15681f91d1a23ec8fa82cd1daa3b446eb8e008bf713647638be30be707ec73644d997c639b405d8dab0c6a1e6c3cc8edf1af203b432989350c21003e5cf800f05933bb408cc6350d1502460a08d80801f1e6c3cb811905922f8c7598efd0c822f8c0a08d85005e2e243cd879905d2197c45891e715b60b841798e371e02003c294809085931a2c31a927b088e22f20a0c447171903563cd8795093a23dc06a8eab00523b0c5cf8ed90c322e240a08ee50ede136474882c91dc2269c468917d060236bc11d84e783f239c2164c0291d862e7c76c84d905923a4226cc0291d862e7c76c81411dca1dbc7558619171222c464082e105e638bc774825b8d9a190c33188cf11ce4cb20a0c02909b23b0a06ac0291d86127406a8daf04b63b740a08ee509b318e434542c983f207f473892b91af9096e3cd879516f1050675584790f3e1b7475585750f2a160c28784fb19e103560148ec3173e3b647558b89008a1c3c0ea82ad0c723b943b78141059a03547024141893a188a06ac61925be139c8be85f3265500a65c48029093a096c26c80d51db2191430c88c11dca21ac16485fb1b5e011438781d50c460b347028e8f10fa45f490e88d1028239c40fd8d7d0cc623ec916414197121e5c7278ddd0282459c7704623808a0754387834906ae188c40a45fb8052127412d84d901aa3b644608ee510d60b2476e86190c8a0f245c4879b0f2e0c048be88d10bf6434c1668e9103f21dc473889a713e117ee30c830122fa23448e384791dca15d43ca85831c0a145c2808bb7139e33c434685fb0dbe198a435cb89017618d43568e7103f607e46be8e91007e23ec2378edb1dd221ac70242c98422096c01484d901aa3b6430c8b891dba0b247708677114613640148edd01aa3b641648ee10cee0fe424e825b11823b9430c864507922e2411d8e7103f607e46be8e9111f63ba4366875f134e2344967845313810b2626c8029093a096c06a8ed911823b9430c86451712255c6d7823b1ce207ec0fc8d7d1d2223ec32c8ee923ce1d7c717866325020b224abc79b06b60d243cb80930666094a460c61917121e6c3cb863912ae39c435686cb1dba36bc23c8301110223644608211253627c61998ee0918318e40ea88c1007e3a440fe8d7c92af07ec0fc8d7d23ea3a4206ac029093a18bc75a862f0f361e6406a88f98ca6184206ac4d900523b7447c8ee10cee096c30f862f1712005c485821101aa1b2c451cdaf08f2228c18040d589b200a476e8e71002e242c1ad834904a60d444ab8e91078a03524abc4d904b600a42ba87950b06032417f8e050a2e3b9428088ff8f3e281a47cc79b0c9a1e5c35f44d989b2232e3cd87970cb21afa446c05f007e491c0d7923c89b313641fc802904b612745c4879b0f3215f43cb858311163bf4239888d1de218bc4eb8d011982184432786651e1633f438c853919e9223612d84d9005212744458efd08e60fe45c4866108a6330226cc02907f213642558b8908a6331a435c2ad1bad136625584d884b700a424e879b0f2a21ac757862f11f200a4755825b1d6e12ac446425b84ea096a446c86b1d5e136631786530f361e644f4861084b721ac757862f00523aac5c48dd5095a136444688ab04b6135c73486cb1b4d136602d879b0f2e48e40a0863f0d7e3ada12dc0eb095a1e6c3cc87950f2e22ac46584d904b63adc326861113e21f144fa486b80523aac24e8b890c8a255c5018dd511fe223444888ab11aa21ac73486ad1d664bfc3ad87691d7e135c6d386cb0c723aec3b886e71d11135e23b80e509ad1ab63cd87950c6a08f4356486b971207e40fd8e891aea47d40318c5f10d63afc3b486629407198401483f914663a240fe8a031ae928ce4ab866100520fe45c487971406115c0348c5f04ea3afc75b87b11995280e01f805f123d255e0148eab095612b475b82751ba923fe02d84ad240923e63528eb291ef378476e488b8f361e546f046e19e0202ec6de4623825602e2180c0331b5907b623984750147383405d8d988053028c5c487990f2a0c040148eaf1b02015c31181ed0c7220fc7698e090e2613f416781750bd2202c77c41ed8c46028c0148eaf060236045c48ef509f612d443e8883243a46dc92181ed1df2202c7194623814600a43ad824b1dea1dcc3b08e950dce3be2014c3f90f3215f43cb858300521d6c3b78767049623dc786424b8c7236ea014c64506022e240148d7503f639a43fd8be31d6e3acc4d388cf243a490c1258ebf10163892014c6230c8a028c1fc830108b21e643ca86e1005210de31c883f059e3b4c389402981460c041fc84590c8a188c3708619171200a431a8be308de222c6c684371ac5) (ReplayFast.packedGroup 6 0x2c2278b9f0c9a35e46ad8d8908ee12ac672400b898615f42ba85e5000e2c842618ecd0806003c00587030f1d002e00384c31d9a002a06ac53b0ea5024603986890986001c4438eb90ca6116c04840a3895614946874091800e18ec2c385750b06425c09e8ebd0946325417f802988de237a007c0070c7601342ba858315690036237851280171e543cb800b1aa6355c3e48d48801747f43e7913e800f00345cf800700e60594005400d800e002c261849d00520034763800f1d961ab42f9400f80523a9c0068ec70c32002c261800700e6115c1e3849d17121e6c3ca879708e6351c66189b710fa45f40fd81fd11a239b4746843706663b4476786770c821f644d3400d800e00a4753802f0016130c24e8b890c5e0244765861f08e6487c44088d9001a0844051400d8c5e1e6c3cc890b002e23e2003c00b09861274014835b0692001c3178b9f1d4e35e484780d501223b2c1298473001e3b3c672888d0019003e3cd8799001d03560038029173e35e484782111d4e18bc00584c3093a2e2435686cb1d9636ac30f84730602220446c80a38f361e6494d8ecf001f19344eb8610800f002c2618029000e35e401f8063123d00362588dd8800f002c261849d000e0034007888b1b09003e00780910f3632ac77e40918016130c24e888a801f003c08c8eb2801f19040058b890c32003c33188d122fa450c43880910dc220fc0514091971219040058619001e198c468917d25be13ec1ed816d03d9003e00584c3093a1d6c125876f11163c02006c2c9000f0f440058b890f361e64003800d001e3abc77886570c2218e477a861d1106206c0b3816d02e638cc7048e95056a22da007c00f1d6e1e643cd83d10cae184431c8e6f1d7618540328b8911624ae417080911902317c712825b1d7d024673481f91d11003e0058065098612741a8857506ae160c239865f11621a2c31c850f0122241478384fb0ede4664677800f15d902463458639001611cc261849d0aea160c28780911d023c1c13a8deb01d605b47738a8c81231a2c31c85830aea143c00584730986127403284fb0d1618e4458865f2332003c3b7926b19dd003e2be858319022932006c00707a2002c5c4879b0f3236046c48d750cae184431c8d8d0ede003497f88d122fa1872006cd810c863644038890518be3252003c00b171200346c08d75000e35b40078d5b2286220445581711abe09b458f400f801635d45c486cb0c7203546c64007801600346ba8473078e360432086150d621a241e884c3093a2e241ad83510f2a0d5c2c1827d09b206546038d5b19fe07240228c9500d6320462f8625086e043c6c88d8d059a001c3728c32801b002c1e884c3093a2e241ab8583007e01940078615001a05040ca81c90382024431c80d51b79072613e86b106b60d440e4414184fa019435883d106b60d441ab8583028207040e4c27b163d07060449247004a04840b3810e828309f4344835b0692094c6d3847704422eea006c00f0c8218540058677098612745c4868b0c7200340a08ebb1cde269c46888cf11ae23740e08dd51c9e369c23b879f0d21070625884d90d6d05c625884d682832e243458639001e19040a088d125fe05cc2fd41419712002c06a84730c2a00fc261849d06ae235c8be929b228621c41088dbd1c2a07440b8875081ab150c30e400d8aea160c7348e8108e60032048c03f03aa084430a800b00522e240488e4d1b4e1da423b80c9934e234c94d4091807e0754108857d07a215d43cd858706ba1b54320861500162e24239929b11b6235c8e388d122864bfc3b38dc0801f002c75784731d5e002c261849d0aea160c34586391dea003628784fb19d9002e01480d50016003400780911d8d003e5cf8edf1af1003600580d5001e00a43cd87990aea1e542c1800d1d4e3b1c3178141019210dc70085171da2140432988ff0c21050632980291d1a003c3cc879b0c5e18440148ea703ee39b40e4915b0d9637646d5847901c2248a006c00b173e3abc0068b9f0d1618e477a80710cbe3a545c484b509f61dcc44191b71f5e1572006c0d5001e2e7c0058cd71de219dc757861f086e3bd425a84fb1102220c46c88ed0f3e1db4348869304ae11e410882ad0e1e36ca005c029001600347538cd71d6d003600580d5038200a400681411d9e3a340fc868c801b00340a0c14119ae3622006c437001e18540148b891af23b44006917d11a21dbc331864311f63b520e0c66101aa003c0148b8900e6070417984370c451a363fd8e6c8c473b442ba87950b061164287872885e700a434641c18016188c21b8cd71e0e22c41798f0b0c860702311c00b19ae07f474e45fb8ede1dec74f400b81aa198400586230bf6325406a800b0bf61b4c3118641001e1b7c373917d0e3e07f47448e9f10e220fc6fc471f81aa003c00586d30bf6190431186df0dce45f40fe84b51d111b9e32086151712234433181fd0d1618e43b78e9e8dbf003c30a8b891ae21b7c468877b0cc51b7e6ba800f0c2a1a245c4917d247e0c046ad823b0d961c3c31c82ad1b1a1dec27d8caf04ad17ee2fd86d2886f1e643ca84368da7188c320800f0c2a00a45c48ea71cda35e434686df22fa2344331875b0dce1b4c73546df97120c046d5823b05fe1c3c76882cd25be3802346c1fd1d19188e007861500522e240a08ea71cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc62758ed723a1003e0f7800e805307bc0f990da801f00340f990dc801b443c0f590f48017169c5de4007800e002c00780611d22003427b84031d9a39c40b281f91db10036007800b000e221c00686531db10036007800b000e221c00686591dc10036005800f00c23a44273800b001e003441f8e050052001c59082ad094e08445c482b7027636bc76e80310c2a269c46888d511ae20643fe929b0236047404d8009020201ec71781671af90036007800b00c23a440148007110e2e2432c8ee10122269c0fc800d1db90246005800f000e221c59082ad00523b9430b88d1247e1bac366865d1dd10186014800b001e001c590863b0aea160c167846f1dca144c70284ff0f2a1e5c698832900a734d469987c7194100a6005800f000e221c59080531d220b3c772876f0ec200a2029c76b0ef600a6774864f1db1003e0038b210c761e643ca800f107e0b3c014875b0e1601840a0805280c3001c007802916420b3c22580528053001c0148091087e0182048c0e1014619840038b21001e0b3c09d8c9480c303840518061000e2c8400782cf107e221c25382110c760f3c5c4879b0f320244201846b05d207f430a923501923622048c2ad09ee07f46b18d79063e19746c840298122003c0038b2117121e543cb813d0e0600a2070c007089a12ba051c007110e18ec051868b021d028e0038b21001e0b3c41f88870f320d243ca8357014604f45bf844b23bd028e03080071642003c41f8887055a2e2427b87030146112c704831f01c1028e0488b890f2a1e5c0144061800e2c8400782cf110e018405186531d2901860038b21001e0b3c443863f009a2e242268b8d010204f4746806109ee19e471040a3800e2c8400782cf0c76028c3458e8c8147003c0038b21059e35c431d83cf17121e6c3cc805701463a8492185e9112213dc46a8403091e0ba491a89a71d39028e003865d110d02460038b21001e0b3c41f88871712217c27b87030122425c226844b087e222c05181191ae23a3402b85e90cba3a8208cc4f70bae0ab408c81fd1ac635e46c2831f0ac2364445c865511aa269c6c441199b023b1c02b88a901c3197477c40a39712001c590800f107e0b3c42f87030122425c22588870ef23a5432e8a6a8123136c0a08cdb00a71de43ba8e948053336467187c519c1003e0038b21094e0844007863b08de15d42c1851310be04f4226844b080611ac248848f06b60d24129802904fa10fc44383cf17121dd40298d8d0d6a0cac3ca853480a71e6c3cc80531e02185491a80c91e0d014e156861700a636646d584ff00ae024432e8dc080a70f0c19582990f2a1e5c53c80e10a6a09b46f140298aea160c28987951c123bd477684ff0eda1e7c1958d36801f001c443863b079e003c09e844b087e00a4763879b0f3215f43cb8583246a1974778878b0a72014c77c4029800e003c09e843f08961134443857d0b06028c6c68d711af21dc432e878b0a7200a46c840a3800e221c007813d089610fc0fe857d0b063a7c746876f0cba1e2c75085390053149469e400f800e2c841a48357065d003609d8e708017001c443865d001e002c0038b210052198400691d3110e15f42c18a6b0cbe14e469e400f8a360464051400d8016003c003863b0aea160c8fa800c8233003c0038443215d028e00780a30a4e14940b38e4081473b5429481671c51002e2be80070c76003c2a08583110e197429c80290986100c766879b079e1e6491a800b0146349408c8e7d03f23a748fa846f1e0e13fc70841198afa001c31d800f0a82160c443865d0a7200a426184031d9a1e6c1e78799246a002c05184ab02e239b46d580f11549028e05181f9023212ac7468ed50a5205ac714400b8afa001c31d800f0a82160c443865d0a721e6c1e78799246a343c00581199d9e1494785400b8052001c31d800f0a82130c2018ecd110e19742be85830a72343c05187971a3a3424235800b1712046412c81dd18d21c8c12480f10a9227aa08ccc0f050e2a62051ce6d0a4a3a12048c6cd252a49043754029801e001c014844f03823b1c443863b079e1e6c3cc857d0b0648d432e8ef11df214e40514029801e0704003888716422e2409e8029021e04cc27b82ad06920d5c16c87030ce23a54704865d1df21dac18f4029800e04f484b800f0c76160c8fa8028801f001c00780911d72001c443810f8ca63b1a048c091000e003c005810f1d9604ec2f9410f9d72001a048c007001e18ec3458d78801f002c0038887012204ec00782e90ca63bb2007c00709863b340078402812304643cd8007079e1e6431d9235110e19743298797012207ec778810f1df102463cb8e7d021e3a12005c0070c760244005868b1af202440058119800e221c31d83cf0f361e643cb92350cba36246c8810f89561ec468e400b9196001c253868906b60d2400582530afa0d440ca810f04f604646078a99050e373c0618e0f16c9043e0038b21009a0f3c1ab8583021d06560e081951d9d070600384431719065600581650d12001c253835b0692094c31d85750b0612bc2218ec71cda05c40fc8e8d23ea11bc7688e010a2613fc6844171800e12bc2218b21009a0f3c1ab858309623764087c05f011248f48e7814f0cf6043a0b2c0070ca6221a0a0c7e50ce1046625684ab1bcd002e04884c3000e221c75e82b71d9a) (ReplayFast.packedGroup 6 0x34218bc017062d136600b8d1089af005c50944b3802e2f32258c0171b71106600b8418893b005c47a421d802e087223cc017112511be00b873c88af005c8d04437802e4da2218c017246110be00b8cc4884b005c91d4405802e481a1edc0170f550f5600b91f687a3005c3084025802e00921e7c5d10e6e1ee219ac04107e103562be87970b063a4c06a43338ca637ba16cc05708524bf211fc7990f2e193c3a7422b8bfa1d3a10cc3a5219107ee02684a7152e1f820e4c01f0cd9043e3558633093d03860e2822a81470c7455340918752054418e823e802f043c00b81fb002e028c199407b8b9a1ee2011c61900f500861d591a8803b175490040178046007400b802101222222064c3a5066902460648091003a00840e48482819324d44b9828d036206d406484c30372101407041c98362035a0cac3a50f75032606481b50431032616c83cf07a2114c0dc81c9037203840648195079e0f4422a908f0006183430186a907aa398499b86471c3615bc3be89ff0a72151421241c981c20f6c0e440c98372032407043d386b60f4a212c98b038a25ba1edc0a307b510164a689e9126a257c4b983ff818a32721edca230f9e287a1e9c007049d0cd61bc83c481230b641e9809101c20cd4051819487a724d404880e109860cd4051833309be287c4f487cf14460de41348c4712be25cc06281b5129a0d761468c9c86b338d40d142198c1a180c1e983cf0432127c23685b10d4d0cce4d787d5143d0656304860307a20f3c335845282830dd419940a38282028c5058a23032a15144ff415f864a057a1abc2910eb90d461c1917e801f0ec49a8400d801e00321a2c3ab06461ce45cb8c3686670ca41e2432fa416118406584c522d90ae61cc82b8863f137c22a4301800e233217fc1c505164242179c8750ff10ba614082c984060ade0658dc884af0684110d2a7158d07fe1d2935083cb0e140cb41718b622ee20afc2a107562f1a08dc29f06121c743b140a3823626bc051810f81220386100892e814706d449a894d0362257c4f480210362007406b81b50122005c26680c50146275c05a84df01363dca051c1710282282c0d880a3036a0b6419680e1055a1e7430183d107aa07940ff815f021e44ec2f581111192209c419819f0a4e14a4800415f8282180c011801d002e183c38981370f12057c0ba41ff879e0f540b68451233a3ee408b89fe83cb180c1e8860f079e0f5422c878f02da467438941ab985e227c41341718f3a02440e440e1812203843e283cf1322289c0a08a0b0a8a27fc0b5c7031515046e048860d0c12180c30787d31ba5028e2db85bd0b7e16e408d40a190621cb2048c935014602442d3879507a60f54110409181220b6426d89d713d2028c3ca801d002e008406b895f018a05ac0be92451b26026c4a6409187a6028c2d383cf0122127c010801702e21a8c0db80b2812302444e281b707a20f3c22a80a102da095a050c0a3059a02842d385e50c1a180c0d586a907061ea436e8017004202d41e883cf08aa01cc2bf87950cc218240dc866b09aa392c0f2827d053246f414e81ff128a27844d1898706221bb20ffc1ff135e0c444c841ff8b9e07fc4248833144e24d40b2895e83cb182400e824d040a07920d5c0a30b4e17940d585cf0b96183430482cd0d7e24ec8bf8341068a0e0c14d827b13d2289c49a89d7141644e44af894d1302167c23084c70a55028e15b80a30f2e024400e8017004227144f48a230f2225341b989350592136c0b589d7016a05fc8b5809b11c2257a164c935014625340bc8091138a17341e88017079e008422a85e500e6168c2d289ff13ae02d404d84c708563e947d4882d106213e4408872d096603da051c17d0b52028a161c29322ed0ade5118a270f8e06e44d740a1879e0f4416c845902e60b643068603079e0f4422984db01420ba40b587950d4a178c051800706b60d241ab860f00420adc51182c304aa101412b82d50e261e3c1648a1e85d305f44a640a1879e0f4416c84530bc61164050879502d60d1c212917e81430f3c1e882d908a6136c22c8021030a10c430686030d4a288c050816b06920d6c003825505860bcc6db40a1879e0f4416c845309b6116401081850862288c30686030d4a175c00b860f06aa0d1c1ac80a102e60b0c12a816d03ae095c5bf875b05d20bce4eb809b12690ba61e78da51b6226e46cb42d981222712166c5a724e908860bf822085931f0c51342c393ae1a3c4b942b7800e396c77681f31d31096e2e5853a84af0f3c1ea92f08497169c124c5cb0bc908862e7858a8357007401081aa8123024420b801d002e02020fdc9af0f9a289a0f6c429087a10d488d41d18836109c7a741958df606520e4c60d0c12180c3078dd3144e1f145114195879e0f541ff4091882e02420a0c5d10281024604884e1079e0f445868091032a106c2148d7302d507062198f5a832b02441e783d1161a06546bb816a832b02441e783d1161a4e4c0b5c3d307aa05aa0b8c5a526d905ae2f185e10b15024604883d1079e05ac7a584211e9905ae216841b1eb1024621a809082cb031453f414187a20f5448a411b87a20f544ad891512cd046604d9136821f16ac16140e1925e02544c640c993d213144eb40a38f2e17348a9409187a20f3c21d8429223101ee8a1842f263501862fe86050d51)) (q (ReplayFast.packedGroup 6 0x24be8688894924706dc0dc893c923f0eac2fd49158b8e032c1e483cb098612e4452883d2415242e1ba92369213242406380c316c9242660780c5166906b606881ac91ff0f2c1e6886c91fb1a5c1e848f9970634640628aae8eaf169c47c917f0f4a0d041bf86370eae415247cc48f18cd23de2de85bf16e91da61d283790b621da247ac5290a4a41d2463c049118d23b683a852520f5238632781c7003e39da11bc23703a90b5619582d491bf172c8cc48dd86fe1c423a8c3630ea1236e1888c7491a7027c6fd894691a30eb43aa48cf82da0792466c5af037523064588d14917b0de40c848aba4de278c3dc403f80c600fc31c830091530a9c99c485780e2215a451c57b0af2483c69d913a9127007c4a048918b3a11842b6488d82fa174427592a10d8d222e2d6888691130e1465448878c5618a43d2487d82020b8c0a2442f829610ba006c00d000521ae1d38353055212721aac39306a91c7e266871e846f001c11b41d18852074230ec42d0c3905de003817690b7001c7284857800e23f2124c5a304911afe2d686be8d830ddc36040398c4e00e22f5c62b0bd50d6e1a6835a909f001c49843d3820e2b721a4c34907a5212634d8bac8ffb001c722421386e2084a12ec39304b91fee3ca8d0685db0e9c17647e58b8238c2069c39301a50d561428df085bb319c16e42a386aa0a8a122c36304891f862e08e2287fb0cac1fe47d9864a30e226bc3831a5d0d6e1ad84d68f5717448f786090c2d1e7e2e886170f791e6e2e88379074a1da23b8c2a90db51da631192008ecf0a0c3854761825a0aea3afcc1d094e05aa3aac7951c151d4e1d7835e8ea30e3c64483a28e9f026c385473d85121c2a394c29904991c7e14180c719391c762df89d28e370db4215470f9c5603ea385c611018638d2376c37b05a91bae99a85e48467058429f421782f221cc43a82331026085c6ce428185020ee2373c38d100d1b9604c818683cb16d40f246e18e363fba36fc7230ec51b5614f8b408da7168c2f246cd89b61792361c2910771022e045931e8d7f1bec8a646b78ba2367a35ac305109d1ab6259881c8d4f1d1c30746a5860a3992071cd5d01c6354479180ed1ee51a4e2668bc28d23137c270844b0949127624e827a8d1b02d47c744978dba1a2424b468b899a2d9233dc1d11e9519e61e885410c9a114a05ac019002202d22b1c5a307c646442c0851089271e442cc886c848f315c3e987d118e2091c63c41ab835610aa174c5c109960fec25f4247820e2b7462b8367048e31b42e68b430b860e3c53a82e9106a20e441b88330926204c3f687eb10e631ac07d85a318c2179426184db18d231740628e2307f615942b584bf03121ac408893450f722fa438b82890a5e0ee43ae81390606286a249c24718da29d40838add0b9a20d440980fb18c216942f284db0a8e3172123c5cd0e6e124c82c9351075e0e241a783410c1e19e453a87890f1a193436182470b46353a123c10715ba31ac2cd864d0c56315c5a1836717d231a452486c3241633ac2b1860b0d0620d463088130b4a47e40c581890bca1c4c049811109b6091c52a467997d22d0c53a80c318ae0a240838add065605bc0b48c27053249e406d8c6b022e3ed2321d00b0a4e40a2304c20d1b85041e6348609036e31c40da8c57020e133453a4609836e31c40da8c570126190c5a1838f0c1229d463486779a26133451b4609836e31c40da8c570f9a1f4c63e8c7b14ea0a241478be917420ebc3044643836e31c40da8c570f9a1f4c63e82fb18f511f639a86bd1bc9045623084c71022226c3f680f708fa12e403983d70229067609c819c8c4b18ac8c4462387aa1ef230bc7470e820f422b1cc5705122e841018b4301860e341b28add0132158c0dd8c6924163ddc41a883918fa204c4088a8301f231ec26182cc8ac7215c42d88131076062c2b181a28c2316fc6b045978132366c9b142e99a2631a2083c61117421f3463e87d318f60bec5a183850faa31e45618c6b124e1bbc96a86310b6a1e540be8197020e31840c887350a8a31b430786b10d7a0ba45f4410798d611ac2cb86a90cfa19fc3dc858b0e6e041a308c7cd18fa1f4c63d82fb16860e143ea8c79158631ac96a89270c621a643048c4708320ebc6308be908c2032c2cb841e8c1f17443dc46038b6a4b54493858315fd165e2cb8b430b9e174c3018c708b2f31a423085970b6e05ec3078c710b9a172c63e8c6d0f26185a307c60f18fa1744301460f98d2131423085970ade1844307889909f21f143e6847b18f62f1462b46118f2605ec23085970b6e184230bc4e50c2321b4307c83502ca29d2042c5a70b96179459d86fb1c2644f48e8804b010918361bf87a88c130e0c2fd8c710faa31e4561935118d6180e2a28c6c8bf717342d387bd07aa46a2123c13d094908de11b824706bd17ce2e680dc8bd301fc03e80248b0f1ea42b784190f79005e0448043002d160e1c18b8b14ce45fc2bac69907a10f5632a917f0cfa0f522aec7391001150e32692488a8319f432b83d08a6b1ce48f2452b8b9601d2081c75514b61d3a023c047182e0fdc31b87ac802f005c0814517802e3092093c017024d13d600b84f4831f005c0c7450f802e2422280c01714310b4e00b82d289ef005c6da414f802e053a0c8c017032108b600b822c89cf005c58840d1802e) (q (ReplayFast.packedGroup 6 0x1f344d640ad815a06d448d40ad8f9a011e02381b5035e26d449c89f3099a245a023c95b024e2884056804682330f3c96a8657023102b6056898705f6249c96a89590c621bbc2a08715063e177c19d8999072a244c494433b82f6163c2a2833b12550c7e4f2854513bd04661c283cf032219f430140ada5aa16d43cd89270c622544025867d079d012e30b879f0c1e0ebc0154047870a012c4c382fb124e4b544ac80ad008e123c3fb81910cca1cd43c6817308b502b62df817b25aa1a2449386dd078e0f341e483cb1d4a17742ef886f2232225c456847b015a0794088850313f902b60bd849513020cec4e6404b815a04641c2804b0fee25f40f2411982320f1c1e4831e823302b408c84e0863f177c88c40ad88d2174408c80ad008e0c7c72e892725aa0f3c37c867d09be19e218fc3c9078e11a405680471d4a257c2da879b02320fa40d7840b0b7e0e3c2fa81390a7e1d2c3a38def063d11a62e884f3029a14ea056c0ad0e6e029c29f40ad8ba211a4053853b0a7e160405640a782aa029c23cc16103c902b63ca817d0ba216d42c584f10e8e11e4056855709224c2c22c455783ca04ac388869d0c6e283a234c07d014e233a056d30b08b5029e05380ad0049102e4b0895487d326c42a989a4824f256c093935b036a26cc49b81af1242258a093c95b024e0fa44ad87c9024d0fa60da87cd1361049e0938a1d036a15344a14127881606bc36383e9036a049c0aa814d004a11a451587d5136911a6275812d036a16bc0be87970ba2162c04681e514521f544d9440b8d8e387c31b812d08d2155c514840b145511a63638e1f0c6e04b44e389c9081707944468d2c824f04b40da85af1bb6049c4da89dd1272134c48b41278d8e387c31b817d0f2e1744282927923a21d0430b840b08d2049c4bd870c92c3154c4b04987930e28342a989f8930f15342a28a00930324ac2a2892892b325642a2895491131f2450e404b80963ef4951888892fb305c444497b8b5e1e6c4a8488d8f2a22344b9c12d03c9250e3ea89a8925b288408c89430fa624b24a1c7d3128525be1e483cb0b7612da4b6c5bf255618424b5c3b12419259e1e483cb0b7612e24afc58f0b2227424adc1b50fa626b2490c38f13de13344904941823225024abc28f0ea125464d687d51439253e49b87c51271253626689e6928704641004047870a16d402381e50096066c1fb863311112506100892c925f46ac25b433b879a0f241e58913018a171c19d892e823304640dc89ac927b2574499893d13cd119623283d0927f23242d092f8927b0e7448949158362259208cc119138606cc4ae891513cd24d6358871700f5245648a893288af115c01283ed0a212496384905e922b132c48a440f881a103c2fe801107e5248e03791b29243258c48989ee922f25944f98915871e244e062892292231c5c3b148e78196248a3d9c34f068e17ea392c3af0bf504660d9811912b917e62d385e48b330a8418e896c823305ec2cc85f902321ecc48884c309b61c941ed899f1342171c48a80c512f6248c1d7833b0bf6239c1c2893c922316642fc8119059a255a3d9c91b07b624e208cc59907920f2c39282cd0986136c3d98119124224942e38915122e0ebc9a385fb0d620e141c184b71222244c63788a08233031406189cd12fa04641d7894312630e142fd47b3871e248c4e689250f6604661e383cb01f6167c08c492387920f2c2e391ad03451c9651285f98bf217241e483cb1246130c26d89cd1242031439249238bf217241ce879302f624cc4918931139a344c41a88ff036e166c49f4931924624cc2cc85c90f2605ec1e683cb188e24c43d9896b0b364be43fa49319266248c0db85c9073a1e4c0bd8d13106a23fc2cd894a924716644918c470b4e17942e5857b0af206dc4fe83e32276483c0b68d4b26c9248e2fc89330b920e741e483cb139a031468988390fda253425c45f98bf224ca473c3cd0796167c437882701f626b23d9c1b7128517e623585c907920f2c4a685f913ce1c9625c88a5107a29fa2fcc0c513cd17d60bd83cd079615b441e81a08bdb17243d94599928216640db85ed0bea17343c8817b079a0f2c2fc886d106a24cc1c78d1313cd17e62c685a10b3a179426d893e8beb25042f681b70b320e3c3e3879102f60f341e5893912a2168443688351a2627ca2f6c5c70b9227cc2e185c90b8e166420b85d70bf20f1c2fa85ed0792248c3ad855f116622e447388d50e4a279449293510e6e0ebc0d4897d01863fe480084410cc64012491c7d113d9166649885990f2205ec1e683cb0372248c48d8935136a17344a7886f104e0eec366899e929f171c4d0493582f60f341e5839d0b92124c41a8d13134124c649881b9134924c62d1894f126224d42f285cd12af06e44da494f873a17243c8817b079a0f2c0dc89a11246253c48d493589b624d24a7c5a12556344a49ac935129b279c4ea84c7126524d649a89ac928327bc0bd83cd0796171c4a085cd145a1e4c1ce81b70372178449b894f1366344c1b3883519d6204c43689db0b36228c50249458e9614fa4a0c1b7037224dc4a789b3071e0d9c67589db0d9b1694366493b871e0d9c6754935836a24d42d0859d127d24d63c8817b079a0f2c2b6889510621fb449a89cd124a0eec4a1493587920f2c25c80c5126524c62e381b91341) (ReplayFast.packedGroup 6 0x2ddc687893b19e915d634f8574919f329c3e68d40912b2fc45708b4908f6311c64347d7982a2c2467a847b16ed1e7665387d51a79102e2058d3e88271e745e5440b881606e42098aa50522329a205caa50826102c1468bca8a07224c20c440b9a72140c3eb86c1065a102a3ebcaa508261eb61438c148daf4b4c36b90ca8a07140c69c479d851e329a3aecc150512329a3a7c36d031511ee269874e882734fc20981b908f512de05a923c88f7104c25b87ad08f61e74653447b875e2a942ae81b7268e415435e86bb0832007c0d98ca708f60da458487d70b4a19e493a890d0986343c5bb888919aa03142e388330eba21cc0f683b911860c0c3c747d786d2343c5bb8ceb19e9066e0cd8174896f12dc3d6c7ad194d12de44a8413154a329c3ce855d161212dc3eb85a50cf249d40d98cd51a1e130c5bb89090b8e01e43ae47d78aba31b425b836919ea1f5c1dd48a183662dda44ac1b70827104c2b6c201154912de1c6856c88271f4c20988a1154a080425b840a8bff0a4c1938fce896f2a941008aa5096e06c40da8b7717962c2404c92211a1e031430144b7865a1b02209c8951142104c2058d38882706c420984b71a71104e1968aa5036a080458492210826180c0498c151a1e2ddc1cc86110b7620d441c88370eba204c42c886700e601e44648cd5022205d409c80d318da14d465887150cca15bc2bd92af0d22128a069c26101a61ac438b8194882717fc20948af96ee16fc60a8bcb1ac222b695393629143140c6524239846208e41af4895954a34e46538c1519ea134c0d88b770e16026c0da8b088bb3131c06285d8911b1e648eb42c5875e1e5c10282bb01620e040be82c504aa180468b804903ad0b160be838101620aec1af82c504a911ee1c7847a9113343c6898b768fd30dec3f3c29904a5007600e87e68fbb00743ee47ad8f8e35023cec7d11a791d2e07888ea8e8f1a2424046c78b8e03140d546798b4a136c93a4603a28217da2ffc0c3018a302a2fad0bf01ed176671a8a7e8b7b114c32d8d6a8adb0e2c5f2451785120e341018a110ff1140e3e98ca689ef0a7c5ef43c985260f2225bc7c51a8111ee1c58b3e88171f3c69e43d58d12234a1e6c3830bf50f2e1958e3e87930ca47e742e78caa1e54957811305ce191c1509146878f0cb4775433b8cb617d2087c3d50a8214e2056c5d106820d1c8d493730f3d011e2e884eb0b5a1e543d2917f0e0a0d041a3879f26e246a200ec56d079200740d8847a803b257423d83a5003a1ac41e380470f3e1aec4f3833b12fd011e504854d128100761e3847b008e0f241d2801d032a1e7c356871712ba2824056899c808f16f423d810f079248040ca856f0ba2451c99b84f70d121a5c4a0804713aa279c4df897087932894087888912810cee4a085bb07920f2c19d43c788f617f42ff83c70b7a0de428043c792820f1c2a989fc878f25042ef85ff0bfa11ec08780470b2a0f1c1e583cd06f21404500840b1c361a2434f869d12ea180c4ec440b808e25042ca86dd086e102c4c943cd9282177c2ec85ff0bfa11ec08780470b2a05e41e683c9079628a428b87910f8a140c44a8a2b02221fb425b86b1240206542bc856f0ba2261c28888c30a2516f64a0856d0f9e28822b6c10f1439145e4f7810f12821f3c4f6447b821e25444a041278b5a10143d2410f821e049c23d856d145a1e4402389410b2a05e41e683cb065a24e42de89791506145c41345bd808e25042ca8179079a0f2c0d886c112ca25b44c2456d88f625040878127008e0f341e587c526de15b441a8831065a253c9b1897703621b044b186111305145e28b886e88f7043c23d8831144a15b602389410b2a05e41e683cb0f2616f42b6447b824e39844fe810f08f6289228bc5bf122911ee0238ac7128216540bc83c7079a0f2c3c985bd10de225c4c7864717721a242d889d508f6134c4994127821e145c4a081271369180e3f4847a8beb466429b806b05e1043e0878517135a07fc50485f50e2e02b40d8895c815b25042dc83cd079202b22fac9410a2e26b40ff8a090b72043c1e483cb20b206544ae86b10746279c2ef892e821f145c02389410b2a05e41e683cb0bea1e443ce83730c061ce46588d4d0e2a49642bd85b70d6221bc2b688ff104e20f4450818b01260c944d6895d13ce482c4b784c512fe130c4ea86c11202043c8b44603808e145c2fa8791128216540bc83c9079626540ff899b132e16e447f88a10bbe259c25b86b1017a246406289528beb26742fa8a208677482c065833a8beb42ec4a08a09135a39842fa42a98552472a28bc9410f9a145c1c5838f144a26746a6895c8a2f25043e68a250a2e25049a883af12fe003c4ae85df11ce279a28bc517128228242fac54513f9145e4a087cd144a2504023892d158622fc59d83831412263c34489710a2e306c44984190d2e279c4df89d48a2f2b0c1c18971008e0c0c192899d18ea0a2c4ea87510a2e25722eec73b0e620f422abc3030771140e0238179079a0f2c49f44e98b5a1ea43d283430d3a1a5c25986ad242608b2205c40b115e20c456344c189e213a224ac67f22fd0c2614f83090dc511a634f87ac8817011c1e383cd022e140a1f4c32b0f11011e0238940867746ac2604047808e252a18fc7031b7d02b609f83a323fe14ba023c047015a06bc4a6893c824f)))) (q (q (ReplayFast.packedGroup 6 0x175c00793510376013c0a483d90a5905269a8834f06820f3c39b93532176174408f81a902d205343c680a50cca0b1206cc94d0faa1f343e981531a3234c467e8d551aa611842c790bb18f20e2c0ad8cad02922c4c1b38ceb170605fc05e831701b105266a98cad1aaa174468c814925aa23e45c186990c2e107a0add0bb18f20e0c2e88d1908c234c462585d302b62c4c07d809b0d4a20b436e823391361d1c3d3415b8f2e34640be82fb0b6a249c47c8b830b164d9c1d4841e82a71f4c3e68119127634746808d5702a61bf432389270d122c5c5d580fa82a71f4c3e681191aae0e0c6808d1d1276313c1b18153170e0e3c68980c519d620d441c8b1711321fb44aa85b525aa1b5434483f90902024c11941538f9a04646278d1d0b761f4c6ab8d011a6a25340d787e9162e03ec04d8827105a227c44d887b09f6054c352815b18f904663e985d70ba2003c9a9873703760464484894d12b2346c5c28461083d257665987cf1969256e65b87c5196924fe65b87c9196505260a4800f142a355a468cd830c2108ce11981968fd3313c69a8d01162e308c1b18ac709a6026c144838d105a204c408887501f20ee405f8305161e31f20a4cd5305f6355206cc0bd12d603640a49247041219f43f4482397ea18445a647fb9966154c65047ef899a325a364c7ef0d922d1a3f7c0c5018e2caa3f3c57115591ede2ba86468f6b007c3c747538cb6193c22d450f89d614e4037927881b325ac82c80bd01b20524287474187220e2c5a2472985122b3a388c4d315f513d62d884f48dab16ec23084c50971125611687aa875312543fd415b8e7e0ea4587815b26ea4aa405f822f12a213c41fc84091cce109425f857507a20d4c35886868d93030c5f646a18a7a14e40aa90c48c1f2d8c0ba45d3870615c427887a90e2245fa0d3c20511a1054e0a985d302fe08141d6920d0eaa49ec0d38d870f6a14ea0d3c1a70a7d11a638d8b07022e3212212c3830df211a21e5c3050da90b7649f80a90049064e54c84c5152104a63cb82050ea502ae1c08025014a04a40cb404f8e6e06bc2e8838102fa3a8c0958a951af60f2c307815502ce02ac05285710ae614e40c9840907a20824027831723dd013e06d8425237e013c49b41938c1e0b740c9460f865604ac39b853f1bda06a20c9ca9502aa059c05580a517ce064a212c4030e510b163cb82c5255e0d343f341938e6e06bc2e885710ae6064c4a8853902aa053449b90c5084a208c74d4507929e283a08cc2bb023111e606180c5181106a60d787370ba20e044a8853d045e13cc05281970252009421291bf0352036c13c87c0858b0b143f786c8858b181c30586c8857705540a680a508f109065fb855317dd048608991a8816306bc85d85d1070205f42d980b1057635ec094812102c209041d793450d760b143de86a10c2d090685d85d10f2e036c49f8241069a183c3db811f045e141a307c60f0d4e1d044a787e684831ef48d49321048105760ae8159004925663e98cfe92ab16d439d858292a749ec6c340ab870204ac54a80aa92a315c4551494f8d421a6c1e8493f927e0092283c4e1093e141c251494d899a134c67247f79826154c60f42dd87021fdc16e42d18f0a0b443c6494b8cca199c1e84943899a134c67441ad875a06b24a0c4f10a791fbe15587ee927f109493940a382ae028a49bc155126d02ae0cb80a5814a02aa388c69f0e2124ee2c7893a927b13342698c82927716446794939899a134c6734219a4de278c10c467589d616ac33a4937829a0092499cab10f9e2aba497cb850f9e2e0a496cb870f8a2e1208cc737023214fa495cab30f8a2ac2494c39f17012486143847a8f5b2464552840b188e244c08287ad0d820c9c1908b0918da33d45bb8c411a1e246e1ca87d786da33aa3d6caa51226102c62389190f5a1f5a48cc1b1020924565848913836a0412450c9bb0d5900562da8014911334f43e48d40882703141ac4105820a102c55288a1194e24545bb838f111220d4419881310e6246469e891316120d9c623841317960ee43fa83131a4a22fc6204919871e13545d38c4718822f2c3fc8303060a31b40db8b09158e3494371cb3b18361a5c237433786261fd43718813066e297a48bc4db07c6115248ac1b302092286653840b020a169c5528cf51a1e131c0db8b09013603ec2cf882d1022226c240868922fe0e0c20980f9018a2282489c1b7020923fe1c18ac291cf299c20c4895818e06aa3aec6b10d5915b642483d085cf10646f242af909a0d8c1c68203055e389a055c0ab004904162b688cf08162a9408282e72442329c3ea8b091a1e34f43ae841317964d8c64e8813018a21d45bb8d4d18da0c2c564475d8faa34f447f88e685cf1d741738b09182a22545e5871f1a1d225660a8b09188e33d407d809b105a343c4088ec085cf2b845f882e7174a1c7c64942e797e22b843ae8895188e05fc1d880bd20b2321c35882e7192630a42dd80c706da06aa47fca67017a23ac82c4105881616d45528ca70faa34f4082801592020052082c9270dfa31041b181af16ee0e3c3ae8c150c2220cc4398311077100561d7838502fa1e5450a88ff124e4b5437786f900c208b426c8715020a0aac00a81e491ff0e144938ba703221bbc47f490194ce160c5c588ff845a1cd46f248eb8e5e08b2473cc471612) (q (ReplayFast.packedGroup 6 0x1aec473497589d625d24cfc22d2689252665887390e2a0c942bc856f0d7a1aec15483d10df225243d247a3853e0ad417246db8ae21a642ba87a311ce1b6a4a3cb7b128d072e0e5802490db17049a545fb86fe17ea426c1792262139405047e3851a03866fb80e08a3f0a443f145138b46144a1aac51f10d90a161aa8873071a0a143f142f381c20c4442682f28dbf0a7c36f47f188c2031c26385c10fe1267656383112505266e39186b49333027c7778946932f447c21a8f628cf707b433d499588ba194422a499382fa0e0409449918e6e01ea4acc95919150a068a48365071a0a024c7cc4b0f92313a466c8cd162d1cce4848a6082bf1c54399815e931b2c4c3e78b1493172c5c3e28b14930f2a6c08d8a7092ab0cc4215458786f61bf43238a670d32161a105c20b12a9261661f8e6118950ef61de8c8a93072a449af8bba93031f2467e497f92ba29ea4bec62f001e04624bdcae50faa2c4a4bccc970faa34624bbcba90faa2f5a4bac5ad26ee011a4b8c5ad178a26fa4b7c1c5181925b627891ca92cf0a3407048d191a22e1a4b2cbdb12c71f345d44961a3622f6a465cbdb0f922f5a10cc8cb043113163f684c492bf4a9c9af495d8f9a2aca262c0c50989256e0b28bc292ab0e9c91b49458b6a4b5403082ec92872d343e68b8692772e0c3ea8b4c9217315c3ea8c7891f3175c49f8cfb0faa3552468c7c9170523363e48b1291971f243e28d529153308c3e28c2091232f241848ba090f71f3c67e485797b21f3c5eb421984323552197c5bf065d214e0bc882f26bd201655e8b69164e1c7c52047ad813a026c56647418b6a1e6a399c6591a890f065808acf0d662c5a1a4c3c1069118d63c88890846f18d411b44c5898a23420c9c94d0325029e0a680a6873f0e7c48546738c5219ca08cc11916dd18be06c91fa87530d8c1d44625871e1d0230dc01b0f590aa639982a88b2f1df43124589918a215a10bc371042d120e1b88596877b1f5467e42ed86fe10dc3d442c391a62c5a0ecc09307ae21ea06ac7d5183d013e04e82831d8101261bf87070f4d01164c4828f171d009e0ec8049008a079200dc04f06ee009c14983a1078a06c42ff81b512520cb416180d500350b0e1d08293040a0bb47c78011016a0b0a1a4ca651486032c54e422984522992013c027115218bc127cab30f922aba114ca9d2416290a0f0d097100a093a013c04f03c208a4013801b0b1217fc06ac0d500d6285c91e82c281ab1b040b48377052624a42ff83a1040a14fc06a91d90779006e36083a1052608141bb84830cb2479c1a485ff12523e3c458853f00360ef64298bf306bd009e02781e10d8205cc0138589036a0bb650b84b70bfe0b0a013c1e1009e120c2eb84df0526038c3608027074208141bb88cb05da3e3c0da80b483c307840278377125235920f0c22903c2311c118827d0b1224bc06186111072216411888a904c208641de88cc878713341dfcd1b0f9e3462163cc7b0f9e31e210cc7c90f9e355a0f0c1e1009e0864994822903620b1a1dec6b31aa90b1e06d85d709be25344848fdd050e08f661187c9183d08c630d8c1e83c3013c0d880db129a175c26f827d04520ef41e181b503c20efc4848ad1039e3fa400181f32006018c8ee41e181b625342eb84df04fa0efc56881cf0006242479181f11fd1073e3ca8377047a08c40f093370f4e0d7c0e781cb15a507863ca823d04620b1c0f048d18b764712163c2c70f4d233669087c51a3d186e3e78c208433013c06e90bb04310efe49783bf0f9e2c54610847b19fd0efe67e8c1f08f62c4a159cd310f9e34ca089c0dd02264d3a04bc2b3012d009e013861b0d120efa454cb1f1aca21de0ab894490df18a443b47e992861f2449c47b788b6115431692248f333fa486e80e71e891dc6278877082b3056445447718e8a1dc2114c04f06ee08a431743c18f32030c1e0479996d6031c59c474799ba1f1466f46a79a361f1468e43498f32253c1a4462f920e3592310c62109f613f40b6904a8c43448c0b684ff2079174e3e28cfe858f0b1c1af458f8c4234ca2c4c1b1009d14e6393853885870a4c102837724220b0a296c6010c0e19b227cc8470a7d11a6143870a883f031c5af43e98bba1e321ecc2530c6a09321e0c0c518210ea61b7836d15d10c5e21e84331e9906a61c7828911a1013e02781a9058b29ec15dc7d5155d06a602780b114f6311c3e68a911566174400793530e6e28fc5308a990326052623080cb083d02c653d87d31561013e0278c4701b202c408cc95d021f1f543e98d5281b3256c3e687d31aad02c62eb800f009e02c40dd404f809e13ac06c8119127e25742e883830b5a011c3d486990d3e1bd4202810f0d4d046606c804f09d6175c47f895b0ba2003c9a9873726a20f3c29c834b06820d341a78657078204641e888cd26e5046637f87850c5218bc14c824e81b3013c27587d50f9a1f4c06c89391aaa354c3cb85d10b5a011c26b86990d3e2e0c3cf8617069e0ebc2c589090b12346206cc7d30f9a013c47f81191aad013e06c87fb01b2013c4ad814902b73a8c37e87b70e760fa20a4c0d9009e052463b8ca11916325c6168cb715ca16ec230879302f211a404d8827105a21bc44d815389f221ea0a4c0d9009e256c0d7895519162d3464b8cb7018a059415d88390a7e1fb41fc86d4809f) (ReplayFast.packedGroup 6 0x337233dc8b11d5107b632e853e83a3436c79a81fd21e1070633d81ed03a2070236cc701045a02f21a1c8131bd228d42fb8d9d14ad0aee26689ca82b731ec3e28c7c81eb186c16b809102b62ddc07a8bcb0e3a2a9207ac2d701ea056c2058cf512260c9c1ba817123f2222434480c9161209f455289a31795056e07a815b05ae1b6400d8343057624ac38e896086871e7423581b50b221b6c1a186470d121fdc4908a528fef1c743f4c9bf15311e760da832726520324358827d00360cbc36d847b15311b6e51a871d15951b6607a82d7012206d451f801b16462aec161c71f16c9056e0ad80f505860b5a2e9c5d31a010ece4c08d008687093c46580c30fd20a0c47142c38586006c0da8343104e20cc3088a9086872bec2ca89828587006c2df81b505860d0c4958d6112c220d4409936313150d0e1ba89a9135a05c48fc820305060d0c466435f85064952161c5d10ed20aee0ff801b073216fc499885726523584061820305063bda0adc0f505ae02440ad801b0576006c0ff81b502e220143e28b29157e290c38f8b6a82b7006c0ad82bb94762c740da8ab70e3e2d5a0adc8d10ba21da449741078112009207ac2d70122041c07a88cf194e1f4c69f81710c8e285467a86891612234c4738bca81eb1b6415d80f501b225641e786b102b61f4c1978d1a82b70cbc64b40f58db20aec1cc832b1d461e541bf86fd1772191c0ad80f50a42249c3c785770b1a1a2403083b312ca18a41e882030d020d7c14e86db0f9a0b0c68046db82f6322c65b8ae5013e1e4c1b8882f03150aee195894305760ff236cc93f02e20f3c35883fd0db21f4c00d89891a360b245ec46d9927e05c41fe83cf0d62006c5228c9705922ea21fecb4d0fa62e1215dc6fd0a410976582855115e1041e16b80910f3a175c0dd801b12ee080c522893b0b7e23e485d810707fa0aec6b080c304b9106606d8dcc87fb175c08c88bf0ff50b5e5f086d90122106416b86db06ea006c3c583fd18251b6e59a86db14c224242ca8c23171e257c53f46db836a2b3a16bc4190db202440da86db05ae2cd45678a6102be186c3c58be90b720e541d1813f106a37fc2a5881302220eec6038c1312c630023c5c5450c350b5e36c86db06560b5c61046db8db210641d28589852a050220cc7f70fa62fd216bc6fd1772161c3238a670ade0d2c34c86db08321e1c32687b881eb1bf41bf832b0542361c39f80f505ae16243c547f78122175c0dd86d9142a1ab45fc46d9846222fc3fb40d582ae1d3432f853e8123024406a81b117e909ae2ea817f04d5024604881b101aa30b2155c6d90555120e62787c518990246241809115ed05464d78104812305440488e8b05e126c63598c96927f03642d888948907035424181b1127d120e0d880d5196e120c00d810501b222fc4d7c5451941258e3818a68890726bc52280d912c6191c2418a7a8ea71d4c3ac49af836206bc57249ad8b622ee412749a9988e05c446549a78506268a4d2cb330486483a241c20306871a24241426b8b620d0c5d380bd20b210641358e5e92730dec1fe489597720362142c5b90b76343a103c30b18f9043e103927281ab043c14280d48f5b1334607410f850a043c3d687cd0faa314c53782fb017a30f456b86b10b76031c1b3871f03562e6c6238c34909b133461d47ad821e0a143ea87d318a1043e14282bb021e0a143d6861b117e1f542a28d308fbf133458047ad8512043c1bf8285076a175c0d787d507aa02e449c829709be0ef43d68f9487ab09a447c410f821e0a1614283d5109a29b43ef895c909b0f54142884d17c21f7c4d3484d8c36269442685b906ce1f3462780bd188e30ec35888951865269630d87df0f9a22fc2a28d3487ab269453089a5050a29b40d78a3506fe294c4ae82690c8e0f5454849a5850a26945f083b51352041445f8545182526a600789a78f9a308a4d2c285134a213414289a517321c7c61d49a5865606bc37e87cd1772191c2d889a510fe2c5a4d2cbb90b62191c34487cd0dfa0cac14489a317b621fe43f80bc9347080c2414285850a1ab63e98c20850b0ed414280b087fb0cac38183fd1be61e3c3c482a518910a160d783b50bae1f343e98d570d5a2c5482c8c7b06ce1c5c68d80c70509265e3e98c4c909b06bc56a47df8762161a10ac17b072a1e441d1883510261f7c10a85f68d5b1ab431744578b56115a3ddc38f0a811eae1d58739064a052c61546e3853e0e8c09f90c088cb11b48ea83eb08c91ab66a68118862f1ab418b89968d5b10b421c843b1e9d188e7b184271eb115fe13583df0e250a9e2bb857f0c462d82092c2a7024a48ba2b3c5c110990c6e18d82a116e64b7227ac765214113a627a84e90d2e1a7437a822d0d5913d65c984e9024e1c1435e86ac86872e9c56186fb16760d0c1a091bb0d2e10641e887bb0c9a1e12260c325174e1b8a157c8131b3a061c2b382ae892b13d434b869d092a185c37b84c089eb16c45c88b9309ea1c1c35e87aa933b4bdc92a46098d7610122dac3af174e16d40c88343133a08b430483d0933b1bbc8dd45b58c0a1af417344b38d2e1a742594027870a16d4976802690db118443642818502482a2a0c367133904be29f89510a8245fa091c123025e00924d0c7150e720c94273878891cf191c37e832b0d32239c3c44901875e24042b793450f7a))) (q (ReplayFast.packedGroup 6 0x2c4c67e891b1a310b9e0bd85d709be064c2dc86db1bd2261c5498a7708c21d8c1d1813f106a38b41aa42e5822603f430d8231188e0c2451f8abb16860a7c183854d166e2d6c1c9871b104e2194173852905c90c2608980fd0462311c30d8309098a31e436b8c1e898b0ab408d8be918c224844e643098db625b436b8a76822703f408983210d81044e0898a3f046203f41398c4706122e0a1a9d00303e63fa2089c11301fa08c46238353183e2c4c4908cfc86a7044c11880fd04e6311c184c5d70326137c06d890920061ddc1908fe8822703f4267861a81fb03f48cb823110f603f4089830917ae31e45898d19124e3f3436e883510c22622184c3d302360c245848b010f364ca47e685b10d6220e42628afa86131d04489411381fa044c0da8b12856f34645eb8c1f1626080c38e8283124e4b5467e82b70c621a5c3ae4113a17603f42a6891481fb08c408980fd16862e0c18485ad0f3626d2089c87b046203f41a98d1917ae044c63c4353830a175c2a681df0f3616b42d888910172064c26f80990eea09cc7d541df9a1e31b45e58113915a3f3207ec1130b2a061443d823106f20ab42eb867d0172064c26f835312be1d3c4168811064224a47cc827d1012077c07e4353a1760d4c4d185531a490d4e85d83a5054e0de43cb85ad177a4cdc38286f500c213641168353032919f61bc91f90d3a1a5c386430986122dc2089c9db10f608c41bc82ad022622bc4ef8b2312e247e42a68689134e2cda089c3a50f364ca42d681131fae19f470d49df93be34645eb871f183d277e08d8be9100a2e824eec4d316b1276e1188379052a24a243dc87b04612286550830914e921ee1bc82ad0bae20242678aa50f3616c40c984df00060714529470d914224a236dc11b14e9133e2a68aae8567482c54c4231899e24bc30d82310d820c840da82c7131a0acc1d14231926624bc30d82310c22276c159c835102624cc15685950e362b1c2a5854d05661b6c386887b1a05133e26789db836a2632267c857125e24cc1e193631056218c41688510132165414688e3018a34643b6831483870db415681c31642133c4ed497192e215345b349718a3615345b68b2512e22d6a4ccc71f178125b652c811b14c5236e5638bb68d0f080c34347f18a361fc23f9c54517dd1fc64cc85450fee1c7c56f47a9851e238a396c30503510ce61228bd506711b0e2dc8363071a0a2436184cd018e0ce4396871f04061fc456c472d973a06ac56043398b720c1419c818a8d871b0c2a28c628d870a24182818b048a21d409c881305e202fc28b8bb501f62b1219cc245067221ca305c527097d16461b183110d8513de39b878c8673149c3f942e7860e13da065c17b241620e441e87ed0195062e1b1917482a711f430582e6825f0dc42c8809f031620b444d883102f2054a087d3510696043c1a08737079e04bc4a886f90f510a2e14588db038a0ce44b6415382a61cb24edcb03160d267e58b87cd15c91ae661687d5189505ae1d7816b183a02bc35c863b133d265e4cb8c2c93b332843ea8d3093af315c3e98c7a93ab2c8c5b289bf16b1251e28d8c6b0f8a2f244a38cec93a732843e98d3293a3152c63f47c998f21f2463e49cf96462d0c5b881c5053e0c1c4b447cf98961f3c62649cd959e2b541e986d7157527261e98abb0d6a2b5228ecb3517d20b5c5be8c1280930c74150837f00921c1c7c540cb8b72032c28e46d7860e1b5a4e3c9c71a360b2461049c78fa62fd41648c96938b2ea43e98bd88c5f175c317824718f5270e57287d316291b8e3c88e268daf0e6437146d5874604fc182829f0dad0cee19d90588a3b18d428e86d49383052c65f49bd91f230b24b1c39912c526ee69a8117189d200e1888c4e8993044426184c9100634cc08b8c4c8993346c2648cdc936f1ce429a92590cca160a4cccc930a8a324249fc7cb18591e7e74b86bb0f3d214e1ca838f18b11a8639b86a1079d1ade3cb85d109d61adc0a6815508af214c22b48f9927e23e244ac89511f125a61b6896893070e3c46d431b86ea0c6a4b6c37113310d4e75683528473001c11c434791f23e0a155c38f13050a9e1a382a6834f05fc0d3410f8e6225b207ac2ad01e9043608682aa815302a408746d78726430219bc367066d0d4e1a986d68e1b0f8c583874f0222024c3868a690c622222386ca69227613b438649b58a9a2dda4d9c379117a2e9c8fc86970cca0fa2174c0c505d126be14f83d284af16fc12b481780d21ef218ac315038a0a3440b49ad82de07924c4c36b038a262223fc4fb08fd26a658583ce934715142a68d3093130c1c64f4983873a0e645fd49818af24d12092c14b02490cfe14f833f0745258e14f8e5890d70e9c43584d890a7060c42942ff86220bfa285c1370302142a4afcafd1379234e27380bc9113283c8ce48538b56162c2338456905f41b429390ee8f734224293912c8f0f02f4666867d16751a1e14f839310a5182e1ad868686331e1c18c87b88aef28540dd439f977215dc2b781710c8e1bf43ca87890f1e007c18c920100c21aa43058681073e1d62402c8ad1c051fde5d1854517491f165b8854516ed028e39f80a285bf153416f47bd9162079c329845a83db22c40f681e68f3b076c105812285db0e840ca87bd0d7a1aec2b782ec8417060c10546d98de61b6236dccdb0f9e) (q (ReplayFast.packedGroup 6 0xff4089861b0b7202c42a28ca1134218bc1ca83a3027e33ac41a89d11bfe256440983e302221d3c534913b01261bc4283412d8b5e118a065c1290226032c09641538252478a065c61b07fa1f4c5fa801b0bae325c0a880cb12b21d840dd412d82520ff40588cb518420d8c18881a8822704a42eb812d12fa246405e86b101fa416438b8d4d138a02c44eb811302a6164c3e9828d032909164498150832b06bc05887ef0bae25f405e89c51386238c05f815105e205a419f4153996a346c14784cd0671044e07e812d1a9a04a44eb80bd0d62416438b89c5016229140a987d317ea044c0d789c282a732d46108305048a2f5428b412d82520ff44e280b101fa0654131862f02a64d4c08283a3106a22644ab8cb5192e274443c895902a204b4534913b09ce26020a9c129138a02c407e8a4505a6102c1e786b102a60952169c395053e05ec09483a30ea220d465a86e317e9098e09480fd21761c5408286b104c6268414ec54513a5098e1fe89c5148a271a0cac12907fa271405880fd13864d8c41388330c22065431783a308164d4c12ac6ad17e9065609483fd016227144e19363104e20cc308809901fa42ec0828263148a1ccc3d68194825306c4094421597420f4c5f4871f18d104a60da8128833f107c59741538c22030c1cc899c81f3031407c90bf033d04a609480fd03fe054c1bb861b078e09f414982151cc2311c12a82ad139a14743e2847b0a8a33b212ac3230e2a32c439c856f136e4cdc2a1878c842b054c07e8377078e0a4c094832d042a0e9455c4231a2821d3a10ac0fd196215ec38a86b104fa186c2eb821515762b3c3ef8b010e160cbc049854515f614d45828a491ab1085607e8909196215ec38a86b104fa186c2dc85d706da08545c2868b16ca151430181ab16e2024c5ac8d59149214d210ac0fd0e721c5415682150afe1e2210accb10af61ce438a827d0a6a1e24524864d05a61bfc342866d042a09540498195098626944a642158ade15e459088c70a21065638586031841054e2eb80fd02a60de4730812903fe0ab40ca89490b6a064c26f880900061f1410a81c5159508560ef8545128d065607e815306f20a541e3415381fa0cb40ff840b025208541188263053a2aec5918b650a8a2a0c04c8b71105a152c44d833f16aa21e40ca920116b2224c39785790af60f8c0a9849714a10a76184829d05ce09fa184c32d067e065438b834305ce0c241e94343910a2e8219fc6bb09ce140c3c44309832a1c5c44242e79506209c41983a318d20b9626680c506b9098e11889a1053a098c15bc54516e10a762a28bc884c71c54358826304ff151458242638b7215145418d09104e13340628833113e182c0cf423197b22e1458a9363104e15144198d330746268463d421581fa07fc205812904621e442c9836f04c608545a18abb16461a1c59a42158f22085414e827f0a3a2b3a14ecba117922df4565421586de164c484829d159e2e3c3d68be911c60a7c10a429d86de164c3c885b90c220e6441a88371026240c433827f17422b2c5e1813f19d637fc3a7854b1776044404987a317621e841f18689111109fe3088835073205ec40289af1c4d098e38a85350c9a0a546a2834484632f645c28b15100a308210dca5d0dae29ca094c1b501fa04a41bb8a3f03fe2a942eb8de9146a0f1c1498a610dae29d438a8cb115321ac42b7857b24160cbc2a2883515222a84409874f0a6a024c524869123a904a60da80fd03fe2a941318a351bd204a4529836b147e03f40ff8aa50b722ac43c88545154209fc53a8f2d053e0e541d182311bfe20d44818343065a086c3d086dd056a24443c4427f934203f2094c0fd03fe2a9409482639cc2080e2a28aa08253298451f80fd03fe2a94529820307320dac5588791046204a453a423182f60cfa094ca6114a628fc38a8a990d6209fc16440fd8252175c07e811905f608c4082896b017e0b144bd861b06da02f435885d502fe1e5c4bb93630132209c416889f102225e426685bb035612f407c83bd08be0a3c57c87fa846308c42dc80fd0bae046409482fb12f60db416280bd0d620ec482c85d50f2e0ab44bc8263188e0e0c10283bd021202fc0d5426381fa0b144bc84cd0bae046409482fb12f6165405e86b120b21c5c4bb854d19660a3c4718339017e2f4c485423181fa175c08c81290462135c2d689a2846303f42eb811902520bec4bd80bd0d620b14522897726c6209c42a854d183e32cc0898203071a242c6e582628253175c07e81190462249c96a863102520ebc14e879f02090a762a680fd12760b146598979071e38ec41988730b2104a607e8231030a24ec162829d020a186c85d81291966307c1e983630e5904a6522829712760b143ea812917ea030c20c429d846203f449d82c50bae046414e8c47077a134c2a68cb3183e1cf4049897313450a7614e80fd148a175c08c8231030a24ec1628cb30ea20adc485429d8bae03f408c823125aa24ec16287d5023625dc4118bf518ae1c7441c80c307320ef442c84b306be1ac440e425f8b2a0b14659897912ee133406287a8846303f48f14129927605ec16287d518ae25dc411896317e9044e1c9936304060a0c413885504bd03f60d881b501fa186c1188c47074a0a9c1bc811305ca1b04094830302d20a74173854d17050b9e173854d18f2) (ReplayFast.packedGroup 6 0x2649b1882d1056204c428886310ea04343e681c5051a259c1138689067a2cec094811712d20afc18183070dba315c3c4873f02a104361b58cb7051e07141328590804f01142eb80e1068e03640868385158604a496a8689055a0844013892702fa03f414d812d038a0a340a989ad02de305c80b84fd2125054e07e828d038a0e743e680450bae03841a380d90dde18c42df82110f2a42441838c5702a6322c49e8061013a1c741ac8bf5017e21aa0a9c6ef0c621a5c23790a10f62087484e412d855a08440138cb7051e0e3c17f82f3012626b2094c0e1008a32843e68d34821b06642eb80e1037503f6070804512fd03860da8045025a0384466832d0d822b2c070810d008a23341bc82ad025a0cb436088090252175c0e280fd0e22303207ec10d008a0384466832d1cc209fc58489b304b903860868379025a0e840948153065a39840d88d0d0d8209f4070815b164603f44138833008a256c5ed415b8252054c19686c1021a398407080fd1056218c416885106da02640ad8117038a259c1138689067a31cc70d415b8252054c19686c1021a39841bc80e1055a20242eb8ced09a625ba070c10d036239841968045117a03845e48ac70a8a209c5e5883313661cec3c686510a7e04e459182230aa22eca070c10d06f247e43448129013203849b14153821a0de4094804502a60ecc38d88271066056c465861b0d820c840d887c9074623420adc71b1056218c416885101360db414681c512ce089c344833d266e386c2d686dd062a0afc08b8d3082a701148fc8c470d12232c04c87e326c504b6094810d008a04b44668e6103622c140a98acf15762bec38e85450c362b2a0a9c10d025a06c40948c4702a62b3c55d86111072216456580c307360a0c10f4153808a2c5a096c129021a04b473081b102a6056c0c881950f162c8a0cacac7104e20cc308878b171d064602288f7182633b438d8827106635845b8415b82b605fe1618b3482b74d8c41388330c22056c3998a7e82b701146114153821a04b40d88e61065a0de462388bd23f22e9c34b8153179215145e585dd0f1a0a544838651078a14fc1c4813904ae273a0a9c10d06f247e4344812d1cc20cb409489a7182615142a88c0113663052096c129021a0de4022823d025a0ecc38d882710661844097c1b111a104b602291f9188e1a244d388ca825306d40868045049e0cb41bc82ad02521b045298809025a175c0c9896e825b0114127810d06f23984550832d117a47e42a28aa513661cec422878c82530114086824f146a398455081290f16294a094c129008a043412781b11cc22a845638827106635fc096822915221e4c0978a98825b0434022824f03620de41088a3f1cc20cb415685d7101204b455289b3153d04b62a2821a82530844022810d049e0a54741410d836a01144c581b10219044e0ad8fcd0d4d0436022892b04320cb408686c112c224b417286a6821b011449685bf0b2a24ac10c88a91ac220d4409871b160e4d8c3a78ac70ba604444b080930b1e186c2a5874707c644ec44484ed09de036c34d894f129602a43c685e90cb61162085c0c50bea3f32084c305031503f638d936311b50296192846f0f190116052812901fa011400a91e320b202f46a6872f045a007c37c81e90225032e05f811281572a645298a35152226fc344854516762a82022c12901fa032c0078105017a1ac482c87171a9a029417d83b10baa05fc08680ab0f2e0ab4666878702161a140c98109008a08543618339181d032e08680ab014a04a407e80c78bae036c48480c7188e064c26f829905223f72063c90901b6175c0dd80c70bbe032a086c0a5025203f4086800f020a1e1c101410d947e02ac052812901fa2a64086861b11fe080a086ca61241620cc439838d06c6291452983b905920c14358871514e902ae052812901fa0ab408680aa82270bc40b4878e821b029c00781051a9a0bec1d880bd20b217540bf8797199a1e1c342810d02130e0c3aa82ef021104363f887f2821702f4666868320b21cd49578787001e17540bf87970b6209ac3d2810b0dd1032e14b8a451fb9031e96a838509be13846b78191135a1cd4332878c814f478c9ad8151021e006c05389a8815704a453d40a5814a416407e80bd0e5e02ac116801f0226006c19d81291a9a06bc4e185950e6a186c2eb89d7053e031c3e985451942234c19f830302e6070c065854b08b631fa065c4df09c2253c54040c781fa02946a6812913ae416405e81130d621c5c30d80b1196a346c2668291067102ae05281af0252044c30d80b113860ea405587d30a8a32843f780fd02522fd42ca80a5017a1ac482c87350226186c2dc80b10bae33349578c970d06031c0d589591ab2024c1438230815704a44e18595075203f40528d4d13ae02f435890590e2e044c30d80b1055a32d4610828907160c141dc887510261d3c583871b0126256426483391a350296065812907fa044c30d85b9016203f405587d3071e346c68984cd018a20e43f68153014a18bc35a87171bca1ac429284be8157032c09483fd0226186c00d80fd055a325c0ca89c30702264c052862f021a0e8c41a889902a21d84096850d03b22562052c38102fa08141d7871519621eac44681db0ade15ec11680a501560f6413891be832b04a465a836f0b26032c64b80fd08fa))))) (q (q (q (ReplayFast.packedGroup 6 0xf542ca836712f21aec35e83bd085610dc04d82331059006e00d8015008a06bc5a64049802a01142eb811905f624ea00dc0450036012403080a3117e029c9a989010fed029e030801b008a009c04880a68093011457280610036028c5dc856f0c8e1a2410881710dfa01240228027134e0b5c19583af26a64d1418c80af048a08b2051c045004e30b2030c01b002a011401385d7132e2d34048897d019101260228a7a8037005402280270bae046435c893b12f60dfc45f8091017a09a435d86bd077a10dc3d38689009226fc00d4049808a325a00ac045004e175c0cc801501b20d1c0248577105101260138015008a30b42eb834701b2285494640158bbe01840cc80450bae00542bb80490156005403080450146270c063935302d60a7408240c7808a009c16b80f50e7a1514049813513a5028e051804512b201241c787d301560d9c058cceb1a350126055801500c2011402480d3008a009c16b80f50a8a328409a809308d100560558061033201140138997016203f456a8015018d03f601380a3016230cc1c780ab06ce33ac61d40b1808a009c4cb80610332029a055c0a300c2011405880e1142a1bf4473832b0a4202ac08240a380c201140518171016203f43e9838f00920df46bd85b3025627140cb828f012619dc68d40fd8146011403081710162009c081837d1af616cc09589c5032e024c07e41038146011403081711386040c4e2861b008a15142a58ca1063e31fa081c0a3008a01840b880b1004e026407ec76705ae034e9a980c982d60542051c0610332011401389970b6a038406380a680c301141628061099a25e2030c5d7008a046401386b9117e028c1de80c913b2034c4bd80610f1625da069c38f008a0b141b38ceb12f1032602280a30bae046401386b9117e0124030801b81a6006c52340618bae011408c80270d72249c37b92d502fa0ef41bf82c504221c744a28b0b00c20b5c1068e9702063792051c045058a009c35c85d70232311c05187d5071e25dc14780c912f604ac0f280930cee25e2064c04504bd028e2eb80450232009c35c837f23f21a2462388bf058a034c064897b02560794049876701460b5a069c04512ed03264d382410147125452340499b42011605180fd009206c445f804500361f12022c0a301fa01140b880490362191c3448a1513aa2aea022c049008a04ba024c0a301fa01240b88193014603f4024864702e2032406985ff0dfa0ca4022837507420f1413e8a150d1222fc0868b1715962bec1ce809d0cee2c02086c0b90bae137c08691b91f5a044c5ed85d91785044e9b189bf105a342444d847e821b34046728bbb073a026433b40d3814603f402480c9004e0b5c07a8171142a22fc2a28b05124233b2064c0fd009203240518a15146a17fc0b8864715221a243f48a528193028c07e80d301e9012602280fd014622fc02488cb1346186a024c045049e0aec022824f036a23341468c9d018a272c022c0a301fa0e9415381b1064e03240248045147e043465686c1188e073c73d89dd0bae036c26f800312120d4a086c0fd014606c40248045117e04340898b6c821b03f405181b1009206d40228abb147e009c07a82d713322d92024c3a5064e161c0ff839e808b028c07e81b5074a0a9c1ba8045022e0bb42ff8049021a04a4089c32702260322094c1df1611043608680fc822f03f407a810d814622fc4d14045814603f419380c9008a0434552811384de4ca2086c0fd0146034e45f82028093012415084b0808b03f405188bf008a03d2051c0d3014606c449640a381fa028c0698219003624e408b861a814703f4069892b04322584086875f036a163c4c587f5104e20cc094840b0146044a094c0fd01a608643af81178a8a163a086c0fd01a624ac01380f505ae20140da898a81a7034c0d8892f074a03f40ff840b021a045c07e81b1025205ac15b412983622c8c0da817f1575043606981b1147d034e08680fd01a60e9408bc3c902be395a069c10d0036102c2df8199074a03f41ba802712660c9c2ff83c505ae09f430880c3107220dc42c886701a60b1c18d82a101b60f0c15c8073146208e440f410d874a03f408681ff0282102c13e81b50252045c0b5917b025a133434987df05ce346a096c5451a122f241ff8b048253043407e81ff022e05ac101840a822f04341d2858901f904361d280fd06ea24cc42b8327036a0f144c6827d0786327406283be81fb03f401381b1167903f608b861b0a8a043407e875b004e261208bc0e1036a04a408b88271066009c6278165187504a608680fd0eb6009c0ff89850a8a310208bc02715aa4d8c5cc40fd81fa186c013854d189503f60da80fd01c2009c56a8099131e213408685d704e6045c09480b909be3eac3ba8c4a825303840138ad5131e04343b4867d0ba2077a08bc54d06ba031461e410d804e120c3e7810d06ee045c14983c6822f009c24187cf01c20b5c14380c303fe102c308883910b220dc43380d3022e1c543588260822f009c613410d81fa038401384830f9e07fc20581b515aa20149b182d7104e20cc1d18545187e268461340fd804e2e62070c02714d9034e09f80d2808b146c2eb82de804f0384022802712ca006c46780d90bae0d1c47f85450251009e02280e1004e250c07e81af133d03f607e804501c20dac2eb834701b2) (ReplayFast.packedGroup 6 0x173404f8aa5024e2abc2ae935313221cdc0db935114ea28d41a78305034e067c55881951542168c275807526e600aa0cfc0ab26a20d049a98a610b9a169c2fc917f084a130c0d74127813e2a9453d817b0156031c51a87d1156242ec02388a0813f02ac2e68a7b02f6031c51a819f155e1f44189811b0a922ac453a8aa10b4e10c440080210e921d0c52981a709d21aec1168a910172049c20288870c66027c28a816f0399069e5298a7b036229820cfc0ab02f6157453a86b50e2e04ac36a8a6082f705ec0cf8a7a82f705ec55981a900c105ee0bd8aaf015606e453d81ad015601840dc8a7b034e17340bd8aaf0b4e0dfc392917f0e121c1c48f8a61154229d42a4830d154a179426181af14a606c61408a98835f02ac2e68c470d322a4430b8149153106b63e88ab0834f02ac0d381b914f5069e0558061034e2ac40bd87d1155d069e2d3860c82f701840bd80ab09aa2ac40cf8a7b06d206dc1958a350b421f1c559855d14ea069c41a88130bee06b455285c3035e1e243c78735025e07220d7c9030156135455886dd0e061e8455084e5092611c454886790a8e2a220d6c0ab09aa2ac40cf8a7b06561f1c55989910a4213dc38081ab825e316a0d4c0ab0f8e1f2c55884d5155d069e0cf8a7b07462a943e88aaf26a60acc530419f837202aa0ccc1b9191506561da83cb0fa21f1c63e8c79001e091a0b8cf091c7505ae0b5817103662c8a0b8c1711752031c5658bcb14a606540cc8ba0832b0d9c2e1816b074604fc41a8839106e204c3f687eb08562eec2d2819517b649d433c84c317622f0c1fd80c5097e24d43f2419582d6266c3e3819500c106665298ba9071e05ac2ae8bdb03322f640b584d500c20a442c8854110ea2f2440984c10e362eea0ccc7c71751065626a8bd882e306e40b54151854a0cac724414f889e010447841418cbe1f6a068c77b032902b6219887122e6064a030c06102a22cf2030c199185a05c40a08c4101a2312c0cf8c4d00c230fc02387cb189d011e27585a70f2a172c3d9804712ea162c33f80ad0c2e140403d865700e901860b8819f189a169c0688c4b028231042e58a6d029e2b540cc8c2d06ce0e3c2cd81a7189e42ec613830d0bca130c0d48be10512030c1dc88e310ea2e644098c4700c106a60b881411882172c0cf8c4d0b4e053c56a8199185a03440d38c4f0bca130c2cd8a6d075e30ec1e680c50f522e620d3c93f1895067e0688c4b03321f4461640d182e205046208a6d029e2b540cc8c2d06ce0e3c0d588351066204c43980fb1866034462681a7189e4d4c4c886b717c215fc14485570a4103460b88141188229b40cc8c2d029e2b540d58835102603ec6198c3b0b8e172c2d285e50986311c0cf8b990272026406841a783321f1c616419f82e202146238c3f0fea2e620a0ca6d033230b40a081a9189e29b40cc8c2d029e2b5441a881301f630cc0d38b99188e067a0d3c199185a0e3c0d48c4f0f96312c536814f15aa20d44098c3b018a170c04c828f0fea0d6461f84c302e229b40cc8c2d029e2b5441a881301f630cc2d281a90bca30ec06288390fda313c1b388a318621f842b2935f034e2e620d4ca6d033230b40a78ad502e217340d58835102603ec6199309029e2b5441a881301f630cc41b87eb10721fb40b885cd09b630ec61880c503521ac403d80210e2e309c09f87e4835729b40cc8141185906a641c87ed05d230ea0d3c8ff033f1f1c6264199837205c200ac01505b1065e00a8422832b00544dc4193802a156a0c8c0150abd05fe00a855882fb00542b04171802a31120b5c015179d057e00a8cf682b70054543415386e21b920a8c015036631120a7c015036e31120a0ce3b1875046608c934701b1017e02f8da881eb33740df8c7e81c32c543e88b1281b303d407080d8826b14ec859853c825f1574332866703c604a6094812a825b169c2c1412b875e4152094c8eb268d045e206890d022719443c6410d82e61e3a069c0d31965040e0748fd881fb437c86c8433002a437c86c902510e213f48c140f98f3203ac0798f1c81eb354c65987c71aa903863e887c3196d03666ab87cb1969034e1478bd681a30a3c07c4095802a0252065c7c7170d0326144838d1b06380a063c1b7017b02ac057c015040102ae00a8aa8814f1acc68d40a38d923f82048c9b117e9018607d8c3280930dec18e820b0f3a3de40ed81ca808b067c51e4027851e2c8a00dcaa1051e2f2200ac5d7004e011400d80d9068e005450a88291859005601380450036175c1a380d9002a1f344ae8829133e23e4323859506ce3404344842b013620b444d84811a3900560138015008a006c4a18091075a03643ca85d7068e30b444a86fd0c8e15bc2b9832b0092299c0d3820505d6385c15281ad01a212740a78243237d0126022801b15ca009c4de8c8b01b2175c1a38c2d0c8e1a244b289bf192d006e00a80270036012403082fb142a2cf2030c01b002a01140d783fc80370184051801b02e2191c37e88e7065621fc051806100361bf41958521117e00543e2401b8146018400d8015004e038456a8b3d06ce024482c80bd001e16d439786b1050a30ec619822d0356007c37c80ca8147018400a8045004e265c1fe809120b202f436c832b0e5e1ed411640618036005402280270bae0b1408c86b9127625ec1bf8091017a)) (q (ReplayFast.packedGroup 6 0x6ac2bf8169021d067e0079351069e4d4c4c885d10e6e168c29584eb07be067a0ddc42d016d003e00781ba83ff12fc2b484ba837707fc0dd41ab812a1cdc0d582d1025e2644326935317fd06ae9a8834106960b549a883410696264439b821f102a06ac3c6421f859e1e140978fd0843b45fc46e87a48437041499b840a829b13ac2879279029a115a10cc0eb0055085e0dc80bc842b04bc05e42138e622502106c5270a4a41c2104d06b0a5243ca101d0870a5244ba0f1c72915c905763b887450da208bc233815c8207040c05e41df8b4602f20edc2010179040e32f807111bd03e607c879902063cc20ecc291050e2fd20d7c1af03970c5c22e80b6838311dc51741a187f602da0c5c45b034202da0b8c15f1f2e11cc7cc415b838202da04ac0950055030e1758048816f02dc0618c7e81eb026c5e840c38372056a05bc15b036e02dc06181d8816f2bc410480b70186336c0b8815b076a311c0c5810504060e341fa8a89176203d441a88751c061fe45aa8313076217ec030418b82e2300405b8c470316030c66d820921763174186817110ba2bc41b383b910ea2a2407ac0b7188e2ec440981cb0fea018445f8cce816f056c0ed802b041a31740618cdb02e2027c05b81df018603ec41688110136336c1448ec10fa2332205bc0f502b602dc2188cde816f03ec4168811013605c407a8213180a02dc0f142138186336c0b8815b076a0eac2fd806107ea30045d883130dcd08361b3838b0186336c186820305120ee443a8813041703ec04f420382e23002061c21302b608240b880c31801078e7608cca83bf1f44601417182b606dc57881df19ba056c10483af0bf630c410481710b6a336c0f1802b04060e3c18987f9041621ca0efc02b03be130c10181e3051e026430180c5198d077e10181e303be00ac1098af11506209c105c8331c76331a0efc15b04120b3466e417184120ebc0ad8203071e078c1b281710056027c66e893103bd05c60b8859d013d05c610181e30056027c04e868f02e2331a104c0f519bd080e0ad81b316a9078e1068b5501ea337c5d8802b02b60ebc1e68cdd198e0da43e88e3b19b620cc2ae88730242317207ac1e3076a1ebc07a41e384120d940ad83b504062ec462381e28413056c1058209041a084c578815b0b4e0e446238bb11512458c5aa80990b92331c71d80c5106a0d6440984c3030e1fd41008111044a333a109c1b702b508360d9815a8417078c104c7cb19b5080e66d87cb18fd078e0d98b5503c600aa100c571245507a62e586ea83cb32fc2f441e3813e031c26a806106c60e3c0efcaf119d6331a0edc1b715e1065e7df907520f2065c83b419d99d600aa061c0c315e6157462e81b3198e00ac5aa920b106621cc09040c395e2135416683db0aba31740d980c303b62f7459683f507b62fac084875110ea04144098047158e2ff20c5c2892569030e12c84d507b6018463f83f503660f6c2ae8c5d060a062c43a8813158e030c51c8a850ea2021408240c38aba3174182818b10ea204c563887310660e4c0d983db0396077c3a880c3033a04120efcb53257e2c6a0cec19d021d076e2da84dc83b3336c3e88cdc82b702bc0ad41cf80d64bea0e6c34104f5072e0bc836301320aba0e4d0db0387149c83341bb818e06ea0dfc6010455069e3ca81a6815b13f405641b58d3a23f20d8c041252106be33589950ce106b668d81a98f8e34720d0c1a1087610e42108f5a834f1e5c06c41a18c4610f4214912a833f4dcc0254091812232da0ccc8f5221905ee29285272119057e881911108ea3e72065c0cb1709046e5c180ab8fa22e1204fc19f013e0184645819919ea02ac08d81a918c1046e645830b02f502ae6458cfd0f963404055811b0a9233b2055c15f013e01841d585fb015506660158c8b033233f40d087cb1a01068667e815f013e01840db8afb19160d9c2cc8c6107160c343e88cff06fe06cc3928b59180e0a240d7419982be172c04f80610656066468084f7025e1374350857124e906660af809f034e018204fc2ad013e06640af409f80c2057c04f81ad034233f4189802b06c60e3c0d7c3b910e620cc6898ce4835b068467e815f00560a3c1448bbb180e06b468083af079a02aa0d6c7cb19f906860bd8305034231820d4c15f0aba34040d3c4d50f8e33fa0d0c15f0aba34040d0806109aa067c67f87c7191506860af8311033105ee0af81b715f6067c0bd8c8a833f06e40af417b82be0d9c0d98b59071e049c1dc88731066057c0d98b59005638ec6724127852200aa090c38b0a3d021604281610d7d046e6458c6119fa048403087d119fe057c0d98b590f96046c680804719e904866458cfd117e02ae3e88cfe813f06cc5ac40758b9a0d34102820902424152015c02b147e06cc055402b815606e453d802b156601d43e58aae80eb01d455880c7146a00ac559879314f60e3c0bd80ab013e29d418286df154a049c0428aa10d4a1b740ca929714a50656182829f12d2166c10982170211049e03a8ab102f600ac559809f14ea29ec18286df154a031c51a85c9071e04e40b081a10d7e20d462a8aa0813f01d455880c7146a29ec0bd809f154223fc2608a5313062a4204fc0ab00ea2ac42d3809f018e28d453d817b0a461eea04fc583084a181432980a480eb00ac55987c714f500ae53d817b0156) (q (ReplayFast.packedGroup 6 0x6cc07188b115c6062a016c1b30059033e05b82031f4d00b607f80af020e06dc066802d019e03b4060827d10de210209bc291196d03b60b1802d02de476450b80c103b2081402b827d039e03b405b84fd09f63c9c7b48137107e4552076cf4f01da3e9a0e7c203048608a44588f4a82df05bc78f82431e4906ce07f8107019a09f48ac80c103b2081470c8341095e0932016c02d04fa030426e848f04a100b613e84a7164200b454b81d8828f030412881fb03b1033e26e80af019a041c0db80ff0182311c1488c97169a2b9462b8cb51f9a16841b988351026240c0c481111112051c28a40cd819a03fc06740cda58203320bfc17f1fe2090c7fe417f843e08a47fa40cd819a041c07f81638522053e64b80c5169903360578107036e053c079827d018207640b180b70456080c7f98ffb019a400a0b1c16302df02dc11588b11fe1053e0578107036e09f406081d9029e3c8c0b18f1f043e22c47904163840a12440f080b506823e3a0a7c227037606ac7908f1f019a3c920a2cfa504863eaa083c1b9015d03fe0d980bc81830a441468ba880e33d8410f8f5680af0a446504055849202f200ac0171e5600543ad8023040608ac05b9099212a496c8494023802a13d400b8f2b00ae008c84c80150402005c79584412126015484f84b509f6220c8db819280ab008c985909880470054330884a802b005c7958023212200540fe9098805f03040c840158046424400b8f2b029e415c02a816321424bac00a82e3212a05bc0c88441088a22cc45d9093000601dc3ff802f10fa0514555901701fe03bc07480711f0a3f24021810682df005c79581632142005493d909482c7005c7958163045602dc84a90931cfe496a0b1c0171e56058c220909305264c2c84f4163802e015c7954023802e3cac0b18203213202dc8498023019a42520b1c023212a053c82b81631caa4baa0b1c0171e5605bc80b8023212a053c82b8191116601dc2088bbe829f005c7958057002e3cac0a7909902c6424c05b8445000605fc7c280ef005505fe00b8f2b02c6424c05b814f21321114001802b01d2073a0b1c14f2132005c7958163002e3cac0a790990882015e02b909482c708ac3939094829f005c79581fd101642448508c81002a4252011c01700ae3caa00bc14f0046110c84a844f2132191400b816320ae05fc848877b032222cc90e820e82ff0a940b1c14f0046110c84a844f002e01741504023829e008c0b184491095058e011909502c6192c85088fb25e5058e0a78163212a424c00b800302ce415c250888f236e05fa107c01702c6000c0a78245095a12ac7e4909d04f2470a0bfc287006313f40c94023a126005c0a780231f0a05fc84a8031041e0a0c447420f802e058c001814f0942091482b84ad039f083c7e44031829e058c849817f08a64254001864b2142018c19991dd02da059c13f83a705f2405c7e480871cce13f425680311a1505fe0a78449213205b40b9901701a24242011d093029e005c0198163000611d401184fd050d008e011817e82fb05f4011d173049d005e15781630a36021c001814f050a42542248443039e4264849909d0ef603443208023202e3e1400b90570b7a4baa0b1c14f08a2111c2269099212a424c0b9909101a2405c12c814f08a242640b990910ef611348498447212a1914068901702c6415c0c8805d05290a0e8db819084b3149c0b19056829f407c84a814f044e0e1a0a7d01f212a08a484c821f212623bc0a785ab044e000c24288a70ffa390c141825904350a0e2e58af884b3096414142af82e6424212cc51b04b1080642580bd0462146c157880b20ae149c84a8449088a3cac100816f21221dcc84f872b059a165c09985ea855f4284975876b055e415a0c3c0ef01d237140c3428782da405a142c527050508064058057212a1104849865100e6405c0ba84fd0402427c25a8883236e1db40be42018f02476a02bc22b050a015c293880b20ad015e02b82a1050a202c1439093089602f41fc81b90402041214ec6450ede0a72157c16921210a9e05e82018402096a152c16920ad0a8684c884b053f191414ec191052b4c141234287850e0a1614290a0850f0fe403983d708b20a1c3ad877d213e0a4e27d84b522e605f2143c3f900e60f5c22c864f261619ac84f84fb096a220c8db817d03261dcc28d8527212233e417a9056850b1d9400a428382ce415a140c4c7005509fe3248275213906664768527033109ce11e802a84e3129c97780bb2309030e1d380c284d71a7431c87a48303060c0c085e884d32c5c3e38b1484cb15c44a890d704b503de04d80c5098e03dc406880f1066204c131c9551a25098685e821f2169097e875821f21e1097611490e683b3076401542598a4e4bac933909484af105c3314193882e064a0c8c4170321095620b83e0849f105c1ee417f882e05fa0bec41702f9091e20b8406848b105c20040b7886a02da121c433016d01e603c80b68483134405b423d899602da11cc555016d08ce21d80b68463153c05b422f8a8e02da115c429016d08a621380b6844f108405b4225883a02da10fc41b016d080e21e80b6835710e405b417b82f6080a053c0a71aad053e316814e833f0d3c153409589aa0252087c28f066d003e00793531322043c09783df18b5043e00787370f0a1e340cf93531322) (ReplayFast.packedGroup 6 0x2274419883104c5092e04f802b098e325a07bcc8d14fa2b9c07b8c98816301a405880c70056092c04f80e1071e0d9c6758d190fa2346a034c02b05b20b5c07f82170d12031c16f8b51157e2d745b5806901f50b7e05880ff042e0a0c08dc11b16990b6612e82d285af03fc10b825d057e1ebc06540b181fe085c12e82bf001e032c16b802b001e097415f8217018e02c458c8cbb071e0d9c6918ceb05a63412058c2d704ba0afc10b8cb504ba0afc01582d705b2093410d839d06ce02c404f42d985ae097415f80c716290b5e0158217018e0b5c16c87c715ca0e7412e8373049a325c10d8ceb013d0b6616b802b001e0974063824d04360b641b4838f013e2c5c6758d1c85b3085c0078cb685af003c12e82bf01fe085c06542d5842e32d2166c4eb05990b4e10d824c839b073457740bd817a089c0dd90e6817b43bc10f90e8803f18ac00f87888113022405e41e383c602f20e7c1cf017904be09780bc85a3460405e42cf951e02f2138c2710179096e12d80bc859b4bc405e42c9a5de02f2163c51301790b1636680bc83d307a405e42c38da602f2042c0850179092e12580bc808f011c05e407580ea02f215fc5f9017904a609480bc825b04b405e412b825602f215dc3cd01790ae633c80bc80f701ec05e42b7923e02f2159c72501790abe3ab80bc854b49d405e42a1a60602f214ad05501790a369a380bc850f157405e42858be602f2141c2cd017909fe72380bc8017002c05e427790be02f2135c8010179099692b80bc84bf1efc05e425d8b9602f212cc5cd017909462e780bc849f136c05e424d8bca02f2124c5e3017909162f080bc848316a405e423d8b4e02f210dc5a50179080e10182431e6506e605e85cb0372036202fc05f2479032e0658b4c82b711640ad420d922e02f205ac20d016a439a107c3af0f3d083605a80b71e69023e10190f08113023c044919083f708f420941e389e6096a0dcc383251645fc2ba86cf128106de0f1802a820f07ec01540d7818200aa06ac15712a6035408384e124f614fc3a681b921761dc426e80d701b1041e10b80bd0b96041c2f240e98466089c0dd8f4a81ab02f40ab85cb01aa49ec8e840d581aa254c0ab80e9063a3f5c9b3926524f614fc461815a81d303544a9815702ea3ef4074927b02b503a607481b70ce614fa0dbc62b0ca219a2074c5cb24f618ac29f853b0e8a165c2b8821c81ab03540ab85cb24f614ec2c0853f0e9a1d1454781b704ca254c07481b5188e087431b82f722f103a60ab85cb04ca13742f240d582ae49ec54789530d5e055c93d853f0e8a03a406a85cb0bca254c26e820d036a4602106c1b90b320362104d1b9176a026457a4201841a08220e7c64d0ce219b488b801f039d07ee120809e83c307847a6822b2231078605b821f1eb1073e03d812b07bd07060708ae4836734643e88c9682e31a741f5826b0e0a222c31e416f835a325a0b1d11d04563d4a0afd271121a1f02097c5cb1162230412d411f82be07040b8410b86ce0d945654107a176041c05e85a701b1041e39f815712a103ce83781ab20d903a62b881570ade49ec29d40e7802a430c2ed90d5267e3cf40fe90f881c71b3c70340d7836a4c0a05ac22b043e3cca057c25f04860972049c0931e7e03ac7b3409381ce03a487b4069a1f603d202bc7b90a521494842402d805a01a402b40678562412a02bc0ff021500b603380af036e03fc016827d00ae024c05a84db03b203cc0b1829102de325c5728c57013e0ebc2e38fcd0b3e035c41c8eb1022902fe40581ec80cf019c0ec80bf015e03fc0b480b502c604ac14880d718ae32dc07181070dc1019e05f80ff00ce042e91e8056817f02fc05781b701fe03040ec80f302c604ac09b829114fe2b9464b8835113203642d38c47070645fc076809e817f02fc06bc0ff01e6076402b80af036e00b413e84db096e05bc148838915ca325c04f87d719d601841b98095196902fe05a802d01ae041405f80af036e03fc02b84b7142e022433c80b3188e042a06bc0ff01ae022402b410b81fe03cc05781b70522315c65b8cb515ca04fc60c8723106a1d2c84440d7823e035a083c0e305220c3c62b40f385222d32071c291196502d6458827d01fe02bc083802d036e03040ec8291040a2b945a680f3016a09dc32c8e19025a038c0c58cb5012604bc2fb81630e4232da05ac10718ae03fc5a680af036e2b940ec80c1016a09f46c5805702c6325c65b809314fe042c2638835013e204c62385f7196903ce0838c5701fe2d340ec80c1005a22c405a827d01e632cc65b8057192e024c3e1810b098e32d4623809e81e708141d78d8b1c321eda05ac27d00e602d40fb80f8816b09f403980af036e00b407188b10f7a115405a849901ce03cc7fd827d00e6038c0b4818b04563f0c22a852709360f9410d8b310a7d05be05c82050d19015e0b780ff015e041c0db802d04fa0a4406081d9192e2d3462b8fcd106a06cc5728057196906ce102848b0d462a5a02bc9031026076406080af04fa16841b988c90222158c02b8ac700c22a5c34484ff0f4105be07f80af020e06dc016816f02c60a4464b8b4d15ca027c07b84c7013601cc40b8f7282df09f426d80c103b20a4464b8b4d15ca315c04f83951f9a33ac41a836111324594076c68901e903367fd85271f8500b601680cd04fa)))) (q (q (ReplayFast.packedGroup 6 0x764051802a8247048c376414d8c02401a0a2c25d059a0fb402cc0590299050e127844d033501de0e5807703150506358871700f61ec407f81358056347465b8b8704e60b4a092c6071246084a08fc06105fe05aa08ec7c7192d02fe11e80bf22fd04362938fe682031a2413140fd82ce066207bc37b02a103ae843824320f903a60a281ab03763e9a072c25d026902fe1a08294806700cc020c281013d00ce2618041042e092c07f8283018e027c0158b65160234741ce836701f6209c409883310ea29fc07583b90f9600cc04a831100c1010604f82170502092c68d804118d202fc14381a8817f0a04034c1b31a35010601580c705022c0407d88271066346c3e8803301fe2d941d187c70816003c68e4025842e407c05f821b054a0104012827302da347464b87c703b6346c5d388f100631bec163402582ce0a9c08280570cba041402b816d02e600c406f80248063010409e86c505b600c2012c0bf04360a940b6802501fe1194082901d019a2cec01580cb018a05ba012c0bf0436041402b82a500824a8c24d863301be1d641e88069024a1a0493980630049037e27686cf058d02fe020833525ca0fcc37f810c8063000c03080310319020e14b8a450105011623c8044816701e4015408f816608ac04740b39e6a08a479c40ad8f2a14143d240978b8e06848d68c1880cb019410f8162811b08f48bf405b948a0a5c057402f80b600ba041c20321d602dc79c407780e601542074073a3da0fbc19a83f10bfa037c0c54069802603fc8a5406781d20782032c163016e3d7202fc21702090176094867080b7016c10f910080b70fe411282de80b3097449b8533016100be0179106807f242401540338056027c2638d188063025c033402f848643f2000c16700020074017816701aa19ea017c44d054d0076020806508860202008c5c703f50026078802a8003002400080d51161001604a806080030024032816702e605b406380ff0a36112403f844700d200040028011206640dc239801d1f6e00bc01b8031043203f2018c211206a1864239823b2032463444088d92536241481c402f9efa0394015401d80be099404f4005800200242238069089205cc07f80051fca017c132811f013d0016000817300121124880816d2062059c83981010a3601643ba8411005d000628d816d02ce0024224844700d2001400e80ff0302000483f8101081201940f682e102b217a404180311fea247402c8821005e1dcc892803f216a06f401a87dc8063111c224911f00be05047d3802b01e243aa000c40900ca146c3bd8191116a22cc40c807703e600c485b9081020207b401f82e1224e105415a84ff00020472018c6150a361dec0c888b911aa22cc03b825703f21904032851b03da0b84018891d21062414834403180623f6c13a90ec8063050495c8ff6803b40fc820877b0c2a064445c88d504ae07e432090272572410a002c009088e01a40c0807f08921024032816d02ce031c07f851b002200743bd8619032222d48be81f30062001412a92190c4200fc00140058a361dec0c888b911aa22d446b8001000a00cc02d9011005e0b840f6405b8c3211cc12b81f90be2190434a8211006e3e044828f7a806f02cc05c808d059100c628d8191116a45f430c9049204640548a181ed007e3dfc170905300be13ec7dd825500b20014017401d8a36059c224807f088e01a4008816d208e413423980312042463444191b7003900c60b6851b02ce112403f844700d20044823904d006e41440c080650c7200c201bc61d0ee6060a018c409060100763bc8190802313f40568037032622d48be881904aa184c313861f21160174867400982ce05b406380ff042e01cc28d801100fa01fc05f84530986093c00e803100b613f40568037032622d48be881904aa184c3138009210e42f402ec0f7116d002601b84fd032622d48be82550c4e184c2f388b3243a2064056824700120174434906101ef0ab40eb405b84b615c428d805b208a404c3bc805d032222cc90e82470c7e1924827890503da40b443b8d870372035a02dc51b0ef60644459921d00ee016c80781ed05c2361c0a1802b05ae03da02dc64503f2091c02d805d20163ec413682988063007400880bf02ce05b428d8031207e403481d877900ba0a7a018c01d002202fc0b3851b0062446c83f87790202017401782e10cf500c600e801100fe01f40b3825b0b0a14fc10b851b0ef60644459921d03e600c485881ed05fa23a417c81dd007e08dc43b8d8705420362018c07f00fa059c12d85850a7e085c28d8645048e016c02e905b1f8207b417e8e8b05f2077401f823704ea361c1508118803b004405f8453049e130c0b381e30bd2020c0b9816d018e03fc10b80730a3600743ba82e71b0e19ea00ed101220e40d483c84fd006e00c4080805d116a22ec00e917d0bde0952173c0f7170600ac16bcd1905a70e3c06285c706ad02fe0b3801104b615c412e84510499006600c81ab05a5006600c82270376446a00cc2d7223d00460b380d50a7e4a6400880be8027004c00c808085cb0b9410f824320890b9681f822920750b8e12e824c85bf08a487e40f781ee2d3a16bc21f22550b4e11482432231060e8b981908163086c0c1915e80d30974169809f0056085c0588c97016201a410b8689018e2b94131c0f5112e) (q (ReplayFast.packedGroup 6 0x42c200cc16701d500565c18b4d0f962e1a005c1050016102a009c0030c0205340c581af07ce086c08188f3116223140ae400d849e0b62003c3731969000e0588003001a093c0038453006a06044274007801a093c00180b1009a2c842538019015201240c5807d030217a40c78177094e2c841bd8015000e085c000810500a246f40094015842e0a6400a4051842e030c0a5829903b20802024c00d049e000c31d84a70092194c0334049801a093c05880030c761b2c10b804903b2005c0c5804d0572037432980508093000c25382350c761b2c00c8b21043600341278007042e02c406180651f1e018c7ef827b045a00b402440658006001c59084a7018618ec365800d049e085c05880650026062a032c3af069e000c0038b21094e030c026821b001a093c10b80b1089e00b442d804985c604143a982008033003400184a71642093c07f800723b2036c02488170436003412780ff01b6000c00384a716424764024821700fa40748da84a30276004e0168016801b000c058800d002612bc01a4013801a004c001401583b2005a009c13d1642129c10d824d04b2004a006c003001a18ec590813d094e1244247837b0026085c03a8253053208b41464013924a085c06c867512710036058800323920026257815a8007002400181730ca60034338801f0cd900360018009066603fc03184a90ca605b410b824f00fe0034009829b129e0b743f389c08027000c004833301fe018c254800d00fe093c3298e87074e05b400b8065040a253c05482dd04f61f9c217400d8112452a001c009042e02c410d8013001a0b8c082866f129601b43c082171016006400a81d900ca212413c800301f200aa001c1eb03ee000c10c8f18802b00540e481f11e6a149c794406d8012003405880130cde252c332821704360b8c08282c50afa083401a862d003201c40b4806d1a8a1e248f0835b0056020438980c300ca005404381f121ca149486d40879e6a149479f40818f121b7400c82171b86311c04a80c104f2039c77180f9012607c42928f3480e3085c045820103d60664192802c80cb085c06b4019842e0a6414d826f1091003600480b10026003401a401381620024009824f09c602cc0388009049e02c400980b3039e019410b81408027093c006c62d108100260588009001a062c248815a801b059c10b8001020a05cc004803b016203fc80e80630102093c229808707ca126c00981990cba394c1ad83d10596241400b800d032e0864086401380c6085c0008105016207ac0f9801702f60a6c482865d0ad9002600980b1049e01e40b98019002e003405d80bd03d600247c640bd80123e6a05dc1f903de00ac0788f868033004c058824f08a60f9403c8217000204140b98299053609b403380870cba00640f980fc8033085c000810502ce05ea009c02b016201e400992a50031004e03c801301fe452c05d801700c60a44133808f02fd02ee10b829b188e0a641228079002603fc8a5816d02e6000410d80632572099c017817f011e0c440308a5505b6048c08c84870e060a8a047c217029d01e610b818b02b6130c127848f01fe023c13e8299053609bc5258383005601e41229345026a032c1ce8c650239023e0ad8217011e051c01540b1a4f6040c162406784360f444a782bc80a30f4442481d4805b00b4015403588aa019a00ec01d0cc222c43ec88f280530c9445840258a6e183c8cd401d8052007400b80ff004a1984047818b049e056c124815502ae085c097931303ce39d427584f10bfa181408c83f7043a1aa450b8205039900a600e801701fe085c01280c70cc2023c0c5824f0986056c1678403002a07d43ba82e6804b00940b480170cc2056c012832b16420054047801d0a3607d479a8d870a7e1dfc0f68f3d00a20a72012c0170cc2023c0c5815b0f1a1e3c4058142803b005c330815b004a2c840c582770c76085c082801d03a205a40148200803b005c330815b0316009413b8b210c76085c082801d03fa085c08280170a4a00a4100816921c900a609980df101619740ba83d106560c748a3401d802e0072012c217020a005c00a81f51e6a007629385251e52202c79f401782ce02c401a84c3004a051400e821700020414100818102e602ec0148177002d00a60f981c3005102ee0588035098600940a2801d042e059c00080bb020902c601a80250002089c0d588e521e100d601a8173004a05b40588131088e085c0b38001020a07240b3816d006a05cc01280b10262111c10b8001020a190c0c680d1017743c4293906e816300d410b844d0886059c000882f020900d601a8001215e0094057806304cd00d610b8001020a009487a822921de499c0b390f70a5203ca012c217030600d40588025017902c628d906502ce0804470882e806b146c8328451006a059c417403582ce113c0b184510a3641940b68201006a199c3148cf9037e08fc12c80330fce02c40f24035831a20bc100864f0cd61d6c01984fd08d6086c13f82c50af6127c05d8015006a05f20c6d0e70a4e41a2012c4c3089e009433841838002041205ec4c30a3202f20b1c16d204e085c0dd844902da000408281670c8505160e58453000223ca098d0e921ea4374068902a81c70a8416880e280b30514098825d00b105661348ae4823b085c08e8d1a8147036c14282170532) (ReplayFast.packedGroup 6 0x85c08280ff1a3232cc5c1838f01c2311c00680b717ae004404580de81c332cc68c80af106a204c04f809d01bf031c58940238016008c3c640dd98f61f1c63e40c1806a211c0e54091812243ec06040d7811205aa015cc6500550116022802a81a7098c015401380260afa068c70f00550326104802a8023004401540c58026084a061d1b90055030607a802a817b004c16140bb824200aa05bc0d30055009e013802a816b004c285404f809e00aa058c013029102be71d802a815b0d6401540a98bb200aa053c10f00550296363802a8147004c45540a182ca00aa04ec0fb0055026e617802a81333f340154097877600aa049cd1300550246215802a811f1fe4015408b813200aa044c28f0055021e062802a81030274015407f813600aa03ec013235101ee009858a80e30a24015406f80260932002c02b013e167c04d8b4d0066325c047806f196e0e7467587d7000a001a037c02b08c2171c0078287020a315c60c80971072085408a405d825a299c033869900e100be017867100f9011e009821b033e0a0c023848f090a02b2023c21b00ba011c017405d80de011c03e8dd100ba01ea03ec01302b6020c1d7815e805f004c857800902e600bc3388b4b054a007c0e3402f875e2914017407b948a0a5c05a407780260b1203ac293016d01be0ef817080db08f45c54067847a0d4201fc21b094900c61c5819480471cec32d80088027085c128825900260054009825104b2032c04a802b170e2d34030839100ea094400982590196008c04f8c471646025403080c7157600ac2bc8ac702a62dc40888030804709440098259170e1e4c065809500c209740638abb169a2d9401581050b6e026c07d8023105a2dc444d80ed1675008e0bc84e501421232009c06f04ba041412c80130556094401f8b95106a204c03b802b018e0f0407d809f06ce019c419887300da15e40118121000604741548c6880f3431c001406f84ba041412c80130556094401f8b951076243c036806701ba036c2f687170a5214947e28fff02d201bc089919880ef096400982510122028a036c02b00ce004c0368e63183d01b612e825100ce004c01f8a7f10721fb442c82590556041406c806d0d6614242e2835f0e32027c6238bd680cf096400982ab018e09442db8349034620d4409806700ee00ac03c8b171aaa03ec3e8809f188e355a03bc02b04b2031c58b807700f3096465b407780ee019c128825d04b2004c15585b70692068c41a8813020a03ec1b3809f1846355c06488c9022201e4156880280f301841bd8151000501de033825104b2004c15585b70692068c41a881300f2311c105406784a2031c12c8013055616dc1a481a3106621cc41a881301ba036c14b8a451fc2005c015809107823c6c12280fb02163f7404f83b9046603bc0c387791846019c03b85f7014e02544dd4013805609640098d1d018e09640098cb7162e0e3c1b38e3b19d620d4419809f102621cc03d804917b602643fa801100ee34d203dc259018e2c5c65b83670afa01ec1dc807d0186081a03ec259100632da03dc259026d01e6063825915d6326c015856f188e0d440808c8e8027004c0154077849e228a009c25d018e0414009806d1602325c3e38d1b012a01844cd8c6900ee2b1c38d8d090982027a03bc01300da325c3e38d1b012a01841ce8075902621d42c840718cca0292036c25913f5004e06382590ade008c06c8013188e0d44344809f04c62c4c3e58ae48027008c062839d1a2620d440988390fda01b406385b701ae0a6c00b80130066027c8dc8358804703141ce8d13106a204c41c87ed00da20cc439881100e2030414d801704ba031c12c857b02d62ebc04f824f04e2008c03a80770ff20c0c08f8175012a04440a9815880ef093c0638ae50fea0dc44518ca080eb09740b5816902c201d40e2806080eb0b6c379800280e303141ce8d13106a204c41c87ed00da0974063810504a216dc2b78071012a311c2c18a6706a21a64030809f0cca30bc38d80a50f622724572407184b2031c0ac8d13106a204c0038ceb013e093c00188a300a6166c563818900c2044407b406d84ba031c08282590b6e068413984b90aca118404f823100da002c001852d218d01b606c8b13188e4d7c5eb4067818e096406c8b1306ce03ec04f8c4711462f5c3fa8d3080cb002c08b402980521e3a026c04d02b5018e1d1813f107220dc0e987ed0fd615ac0ff852f0d621c5c03d405780161e3a014c1730052062a005c00b00ae018c0b9818a80c7015c005817302b60cac59084dd02b6124403c405780c6002c032840d00ae181c001406580c642ba024c0490055018e005800104ba0494001805789ba01da005c78100163744031805109b9002e3c0852d0f06006400581690006041c26e805680c7076c12e853903d1014629680028027093c009400786ce001a010c25900410136298919a80932f6c1478cb6807b34743e58c9680730384573402f852e005a00cc1690a7d002602f815b02e600bc10b801900120b941178231076e00e46598ca10e061bfc03082b103f2056c4d582608073085c3c78515194500660b6815a8013056c0b9802f02da012417280af042e0414004821f0a4e41fc0b3815a8013056c88d800904c20ac401c8843103622dc00c4039856200f401c404982b6090c11481f3095e))) (q (ReplayFast.packedGroup 6 0x46001800701fe08e45b8400b800a001c08d4009802a001e001800b0012001c1c78367015e20cc4398779024e0ee2007c083092a0182003c011042e01dc0058009013e034c00786890d62005c0ce8361011a001a00bc389073a01f465b4011842e004402f8231000500460028003034e002413980870b8e035462b809910721fb400884dd0436005c65084eb00b219c407282cf07f201ac25c845f00f61dd46ef40178472000a008c00300aa08e4650400f8016002404385c7014a026c19888a5107a024a006c005188e0062005c2170102000c3bc8009071e02bc3e5883310e6023c00783d3018e003458b800b056d003e0018779071e0024057883310e6023c41c88590f96021c063800d162e2b2c0058c4700ce0acc020809f0d321a7c0db8acf058202c40d2861700bd002600480c71601003600281c080170e141c18aca8013085c0048077192e000c3bc800d071e2f0c63a809e801300340c2800f002213740058d4b09121244001800509ba086c0d3803d001219c4017819f017e0004026400b8022003c006800b01162f0a005c003000a137410d8017007a002c0044019808e0aba00bc003000a000400b803d00121dd405f80471e2e038c0674017800a19c2008c00f001a0614008801708da352c01b803b0181005e05c80c9000a19c4074401180de086c0ef8072801f0034001800f00de137424780090d2e1a7401e80050ce200bc025820f00b5003e10d823d0d55003610b8c97042e0e3c1b3800d013a204c43a80030ef200f400483b9057601c41d78c0e801b027c6238217001301a4002c75b0007085c06380050012036401c800f01fe046c001809f001a02940ce86b10042214a006c0c7000a002401c836706e632e2001c21b0006130c0374003801e002400280ff0236021c00685c101b201dc0d0806318f209ac3a18002801f001468c4009800a03fc0048b828017011c157802e8013001468c8009001e311c03386890015003e043800f000a02dc00685c3018e00cc4af8cb3071e02b2007c005016e00246598bd7071e022c03b80108017034c04f4009818e2c4c002c0ff0012003c0638217000a2b92004c0190012347400c800b01fe2d92005c0190016006c04a8061001e005c03784dd001a266c02e8c688037002c04a80610722006c00c800d0a36035c5e180c716020c44403401b801e027a00cc00f013e031c005809500c20d8c007801700de13740048033001a03fc00c801b00ba019c344809107a62c5c4cd8aba8037085c28d80490186035c0b5879301522aec2b38b70803303fc005809500c20d8c004800f0066085c006851b167623fc34480490186035c04880a91575002e0078009042e027c0b78019018e056404e8827106602bc0054019842e002400c80c702b10066007809f042e00240b7807f05aa17dc4138833196e028400540178012003c10b800d047a09042c681df013e0564029817902de005c00c8cb5012e027a00cc5c109ca209c418886d0c6a1e4c65d4017847a002410b800f013e00cc120815902de049c0688087001500260638019001209bc146400980320a340958129001208541438217005a006c3c7833f0c6e1c04006851b002e00940ad401b803204ac3bf8169042e0a1c0168009042a00a40068017003a3ce487c906f00ea149c875843f21e1006614380a28013003c26e80bd00e6003428d8065006a0024019822f01fe059c02280db0199002e07f80ca80130a1c006851b00ca002c094812b051a007c02b88250011003e007807700a1003e03b800b00f100360068217020a003c0158095010a006403b800b018e006c65080ff0002008c0ba813900c232dc5728b4d0442088a011c0c7001a006403b800b00562e9c10b8105010a02543ca823d0045006e063802b0032311c0068217020a021404a806d0062022400d806115962b1c4138833015e03fc0134031818e01b4006801900ee00ac6238217020a021404a800f01fe0354018402396c6058406280e50b0202d40d88043007e1a5c0da85dd09f2008a018c62500c202ec3c98031157602cc1e9403181ba2dc45918031168503760578011106a022c4098ac7179102ee58b8bdb170e022c00840b3815e4524084406d80560064623800d00ee085c0828085012a003c0308b011a3a34245e187930062035463440198166031c00c806d001a00ac04a8061013e2c041458bc2816701b400c80c70216003401580130986085c0828085012a003c03080ff013e01241c880b30112009c0ce8aca81670e4406180a916e2150455d4049962e01245c3808701a101b6006802b012a085c030809f192e01b45d480670d12031c572836d012101b60068217020a00ac0368081818e2b92036c09500c2027c0408217010a32840078cb7192e12344138833014203fc5a64019801a085c082802b002613740338699025a299c036894b08121cec00c83e88057003410b8105001e03fc06580df043601dc03780d5098602ec64b8c57196e0e5c01680b3005502ee0068217020a003c0d6800d042e041406f800f01fe032c057883310e6003c10b807701aa03740638159000e02ea06fc09f001a085c082800f01fe032c0638159000e00141c7819d0359003610b800d01be031c01c40df801a102c06f80ff0235037e65980071a32036485d8c79013220cc43980ba801b) (q (ReplayFast.packedGroup 2 0xd9c5b2809f013a024441686891022019c16880bf05420234591806104be013c0538655166a18245b84005842e002a000c001049e004a000c007000a000c10b821b001200440558671188e011c0068b2316e200bc0538001001d002600282170011004e10b8007000a004c08d40118006004402a823100bd) (ReplayFast.packedGroup 0 0xff000e085c5a680070002031c55d40018006001c00480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38425 : (runProg 6 (evenMask 217) (s38425,get4 s38425 0) p38425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h83 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s38425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7143,(R u1 Z3 1)⟩,⟨Z1042,Z4663,Z1042,Z1042⟩,⟨Z1786,(R (R Z5547 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2508 113),Z6200,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3635,Z7357,(R (R Z190 u72 72) u84 84)⟩,⟨Z1203,(R Z4859 u72 72),Z1203,Z1203⟩,⟨Z1948,Z5715,Z1948,Z1948⟩,⟨(R u113 Z2714 113),Z6484,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7691,(R u1 Z408 1)⟩,⟨Z1409,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1409,Z1409⟩,⟨Z2156,(R (R Z5813 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2987,Z6680,Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4408 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5306,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3087,Z6913,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7209,(R u65 Z30 65)⟩,⟨Z1111,(R (R Z4715 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u44 Z1823 44),(R (R Z5582 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2529 49),Z6252,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3682,Z7510,Z269⟩,⟨(R u93 Z1281 93),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R (R Z5734 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2779,Z6528,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z486 76),(R Z4015 u72 72),Z7743,(R u76 Z486 76)⟩,⟨(R u76 Z1445 76),Z5217,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2193 44),(R Z5836 u103 103),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3017,Z6739,Z3017,Z3017⟩⟩,⟨⟨(R Z747 u16 16),(R Z4523 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2339 45),Z6058,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7252,(R u65 Z65 65)⟩,⟨Z1136,(R Z4782 u72 72),Z1136,Z1136⟩,⟨Z1847,(R (R Z5639 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6288,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z302,Z3738,Z7535,Z302⟩,⟨Z1335,Z5090,Z1335,Z1335⟩,⟨Z2003,(R (R Z5757 u56 56) u120 120),Z2003,Z2003⟩,⟨(R Z2835 u120 120),Z6570,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z4156,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2240 u108 108),(R (R Z5859 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3037,Z6829,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4573 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1646 80),(R Z5482 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2393 45),Z6096,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3263,Z7058,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7314,(R u65 Z116 65)⟩,⟨(R Z1171 u19 19),(R (R (R Z4822 u56 56) u72 72) u120 120),(R Z1171 u19 19),(R Z1171 u19 19)⟩,⟨(R u45 Z1873 45),(R (R Z5676 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,Z6394,Z2628,Z2628⟩⟩,⟨⟨Z354,Z3822,Z7638,Z354⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5786,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2959,Z6616,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4243,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1500,(R Z5286 u103 103),Z1500,Z1500⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5962,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z6854,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R u83 (R Z983 u81 81) 83) u84 84),(R Z4624 u103 103),(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84)⟩,⟨Z1736,(R (R Z5517 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u80 Z2470 80),Z6150,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3324,Z7114,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7174,(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,(R Z5559 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6212,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7375,(R u65 Z221 65)⟩,⟨Z1209,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1209,Z1209⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z7700,(R u65 Z446 65)⟩,⟨Z1417,(R (R Z5179 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2179,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2179,Z2179⟩,⟨Z2991,Z6694,Z2991,Z2991⟩⟩,⟨⟨(R Z694 u16 16),Z4444,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6950,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7229,(R u1 Z36 1)⟩,⟨Z1117,Z4723,Z1117,Z1117⟩,⟨(R u44 Z1827 44),Z5602,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3690,Z7516,Z283⟩,⟨(R u93 Z1293 93),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1981,Z5740,Z1981,Z1981⟩,⟨(R Z2783 u120 120),Z6538,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4023 u72 72),Z7761,(R u76 Z496 76)⟩,⟨Z1452,Z5221,Z1452,Z1452⟩,⟨(R u44 Z2199 44),Z5841,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3023,Z6767,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z758 80),Z4531,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),Z6066,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),Z7001,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,Z7267,(R u65 Z69 65)⟩,⟨Z1140,(R Z4803 u72 72),Z1140,Z1140⟩,⟨Z1854,Z5646,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6362,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3765,Z7542,Z315⟩,⟨Z1343,Z5097,Z1343,Z1343⟩,⟨Z2035,(R Z5766 u103 103),Z2035,Z2035⟩,⟨(R Z2839 u103 103),Z6582,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z539 76),Z4172,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1488 93),Z5262,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2245 44),(R (R Z5864 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3043,Z6836,Z3043,Z3043⟩⟩,⟨⟨Z908,Z4587,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z6114,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3270 64),Z7083,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3586,Z7333,(R u83 (R u65 Z126 65) 83)⟩,⟨Z1178,(R Z4831 u72 72),Z1178,Z1178⟩,⟨(R u109 Z1917 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2675 u120 120),Z6456,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z360,Z3830,Z7644,Z360⟩,⟨Z1383,Z5146,Z1383,Z1383⟩,⟨(R u45 Z2096 45),(R Z5795 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2969,Z6624,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4336,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5290 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z5974,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3061,Z6871,Z3061,Z3061⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1753,(R (R Z5528 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2491 49),Z6158,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z7180,(R u65 Z19 65)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨(R Z1814 u103 103),(R Z5565 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6220,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z244,Z3649,Z7501,Z244⟩,⟨(R u20 Z1218 20),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1963,(R Z5725 u103 103),Z1963,Z1963⟩,⟨(R Z2755 u56 56),Z6504,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,(R Z3979 u72 72),Z7707,Z459⟩,⟨(R u20 Z1424 20),Z5186,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2184 u108 108),(R Z5825 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,Z6719,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4456 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z5430,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),Z6024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6956,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7238,(R u1 Z40 1)⟩,⟨Z1122,(R (R Z4760 u72 72) u103 103),Z1122,Z1122⟩,⟨Z1831,(R (R Z5613 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z293,Z3719,Z7522,Z293⟩,⟨Z1321,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1321,Z1321⟩,⟨Z1987,Z5746,Z1987,Z1987⟩,⟨Z2787,Z6550,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4033 u56 56) u72 72) u120 120),Z7789,(R u76 Z500 76)⟩,⟨(R u29 Z1468 29),Z5229,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R (R Z5847 u56 56) u120 120),Z2229,Z2229⟩,⟨Z3028,Z6818,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4543,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2363 109),Z6078,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3216 64),Z7037,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7280,Z88⟩,⟨Z1144,(R Z4808 u72 72),Z1144,Z1144⟩,⟨Z1863,Z5650,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6368,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3794,Z7555,Z340⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨Z2043,Z5771,Z2043,Z2043⟩,⟨(R u113 Z2927 113),Z6592,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4187,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1492 93),Z5267,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2253 44),Z5868,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3047,Z6843,Z3047,Z3047⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z4595,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5500,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6126,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3277 64),Z7087,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3613,Z7341,(R u83 (R u65 Z130 65) 83)⟩,⟨Z1184,(R (R Z4841 u72 72) u103 103),Z1184,Z1184⟩,⟨Z1934,(R (R Z5698 u56 56) u120 120),Z1934,Z1934⟩,⟨(R (R Z2679 u84 84) u120 120),Z6464,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z369,Z3850,Z7654,Z369⟩,⟨(R u83 Z1394 83),(R (R Z5153 u56 56) u120 120),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u109 Z2121 109),Z5800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2975,Z6660,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4355 u56 56) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1508 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z5988,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,Z6889,Z3067,Z3067⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4644 u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R u49 Z2495 49),Z6178,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,Z7128,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,Z7204,(R u65 Z24 65)⟩,⟨Z1102,Z4704,Z1102,Z1102⟩,⟨Z1819,Z5578,Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6238,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3672,Z7506,Z261⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1968,(R Z5729 u103 103),Z1968,Z1968⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨(R Z481 u12 12),(R Z4003 u72 72),Z7733,(R Z481 u12 12)⟩,⟨(R Z1436 u12 12),Z5192,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R Z2188 u108 108),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3005,Z6734,Z3005,Z3005⟩⟩,⟨⟨Z724,Z4487,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),Z6036,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6984,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z7244,(R u1 Z45 1)⟩,⟨Z1132,(R Z4774 u72 72),Z1132,Z1132⟩,⟨(R u44 Z1835 44),(R Z5627 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3730,Z7528,(R Z297 u72 72)⟩,⟨Z1328,Z5068,Z1328,Z1328⟩,⟨Z1999,Z5750,Z1999,Z1999⟩,⟨Z2813,Z6558,Z2813,Z2813⟩⟩,⟨⟨Z512,(R Z4047 u72 72),Z7835,Z512⟩,⟨(R u29 Z1474 29),Z5234,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2236 u108 108),(R (R Z5853 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3032,Z6823,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4556,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1627 u16 16),Z5476,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2383 45),Z6086,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z7045,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7309,(R u1 Z99 1)⟩,⟨Z1148,(R Z4814 u72 72),Z1148,Z1148⟩,⟨(R Z1868 u108 108),Z5660,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6382,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3813,Z7633,(R (R Z349 u72 72) u103 103)⟩,⟨Z1356,Z5129,Z1356,Z1356⟩,⟨(R Z2055 u56 56),Z5780,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u113 Z2939 113),Z6608,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4231,Z554,Z554⟩,⟨(R u93 Z1496 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2263 44),Z5954,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3051,Z6848,Z3051,Z3051⟩⟩,⟨⟨(R Z934 u81 81),Z4611,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1723,(R (R Z5504 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6136,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3618,Z7347,(R u20 Z160 20)⟩,⟨(R u83 Z1193 83),(R Z4854 u72 72),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1943,(R (R Z5702 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2693 49),Z6476,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3856,Z7675,(R Z377 u16 16)⟩,⟨(R u83 Z1401 83),Z5160,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u44 Z2138 44),Z5808,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2983,Z6668,Z2983,Z2983⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4367,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z5300,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z5996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6903,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u20 Z1007 20),Z4651,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u49 Z2502 49),Z6192,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3353,Z7135,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7146,(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),Z4664,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1787,Z5549,Z1787,Z1787⟩,⟨(R u113 Z2509 113),Z6202,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3637,Z7358,Z194⟩,⟨Z1204,(R (R Z4860 u72 72) u103 103),Z1204,Z1204⟩,⟨Z1950,(R Z5717 u103 103),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z6486,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7692,(R u65 Z434 65)⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨Z2161,Z5814,Z2161,Z2161⟩,⟨Z2988,Z6682,Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4415,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,Z6918,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7210,(R u65 Z32 65)⟩,⟨Z1113,(R (R Z4716 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1824,(R (R Z5583 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6254,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3684,Z7512,Z270⟩,⟨(R u93 Z1286 93),(R Z4886 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5735,Z1974,Z1974⟩,⟨Z2780,Z6534,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z488 76),(R Z4016 u72 72),Z7745,(R u76 Z488 76)⟩,⟨Z1446,(R (R Z5218 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u44 Z2196 44),(R Z5837 u103 103),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3018,Z6740,Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),(R Z4524 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2356 109),Z6060,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3201,Z6990,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z7253,(R u65 Z66 65)⟩,⟨Z1137,(R Z4783 u72 72),Z1137,Z1137⟩,⟨Z1848,Z5640,Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6354,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3741,Z7537,Z308⟩,⟨Z1337,Z5093,Z1337,Z1337⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),Z6572,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4159 u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨Z3038,Z6830,Z3038,Z3038⟩⟩,⟨⟨Z883,(R (R Z4575 u56 56) u120 120),Z883,Z883⟩,⟨(R u80 Z1649 80),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2395 45),Z6102,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3265 64),Z7060,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3566,Z7316,(R u83 (R u65 Z117 65) 83)⟩,⟨Z1172,(R Z4823 u72 72),Z1172,Z1172⟩,⟨Z1894,(R Z5680 u103 103),Z1894,Z1894⟩,⟨(R Z2649 u56 56),Z6450,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z356,Z3823,Z7640,Z356⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨(R (R Z2082 u72 72) u120 120),Z5787,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2962,Z6618,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z593 76),Z4247,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1501 29),(R Z5287 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z5964,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3057 64),Z6857,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u84 84),(R Z4625 u103 103),(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84)⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u80 Z2476 80),Z6152,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z7176,(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,(R Z5560 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z6214,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7383,(R u65 Z226 65)⟩,⟨(R u20 Z1212 20),(R (R Z4868 u72 72) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1956,(R (R Z5721 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2742,Z6498,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7702,(R u65 Z447 65)⟩,⟨(R u20 Z1418 20),(R (R Z5183 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2180,(R Z5820 u103 103),Z2180,Z2180⟩,⟨Z2993,Z6696,Z2993,Z2993⟩⟩,⟨⟨(R Z695 u16 16),Z4448,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3102 u108 108),Z6951,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z7230,(R u1 Z37 1)⟩,⟨Z1118,Z4727,Z1118,Z1118⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6262,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z3691,Z7517,Z290⟩,⟨(R Z1304 u81 81),(R Z4895 u72 72),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1983,(R (R Z5743 u56 56) u120 120),Z1983,Z1983⟩,⟨(R Z2784 u120 120),Z6540,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4027 u72 72),Z7770,(R u76 Z497 76)⟩,⟨(R u76 Z1455 76),Z5224,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2205,Z5842,Z2205,Z2205⟩,⟨Z3024,Z6794,Z3024,Z3024⟩⟩,⟨⟨(R u80 Z759 80),Z4536,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z6068,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u128 128),Z7010,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7269,(R u65 Z70 65)⟩,⟨Z1141,(R Z4804 u72 72),Z1141,Z1141⟩,⟨Z1856,(R (R Z5647 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2589 49),Z6365,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z320,Z3767,Z7543,Z320⟩,⟨Z1344,(R (R Z5098 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2037,(R Z5767 u103 103),Z2037,Z2037⟩,⟨Z2893,Z6584,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4175 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2247 44),(R (R Z5865 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨Z926,(R Z4589 u103 103),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z6122,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3271 64),Z7084,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7334,(R u65 Z127 65)⟩,⟨(R u83 Z1179 83),(R Z4833 u72 72),(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1924,(R (R Z5689 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2676 u84 84) u120 120),Z6458,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z363,Z3843,Z7646,Z363⟩,⟨(R Z1386 u19 19),Z5147,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u109 Z2110 109),Z5797,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,Z6654,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z599 76),(R Z4339 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1505 29),(R Z5291 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z5982,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3062 44),Z6875,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4637 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1755,Z5532,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6160,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z7122,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z7182,(R u65 Z20 65)⟩,⟨Z1096,(R (R Z4693 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1815,(R (R Z5568 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2522,Z6222,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3651,Z7502,Z247⟩,⟨Z1229,(R Z4873 u72 72),Z1229,Z1229⟩,⟨Z1965,(R Z5726 u103 103),Z1965,Z1965⟩,⟨(R Z2756 u56 56),Z6510,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z465,(R Z3991 u72 72),Z7709,Z465⟩,⟨Z1426,(R (R Z5187 u56 56) u120 120),Z1426,Z1426⟩,⟨(R Z2185 u108 108),(R Z5827 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z6720,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z712 80),Z4459,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),Z6030,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6971,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7240,(R u1 Z42 1)⟩,⟨Z1124,(R Z4763 u72 72),Z1124,Z1124⟩,⟨(R u44 Z1832 44),(R (R Z5621 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3725,Z7523,(R Z294 u72 72)⟩,⟨Z1322,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1322,Z1322⟩,⟨Z1995,(R (R Z5747 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2807,Z6552,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4035 u56 56) u72 72) u120 120),Z7805,(R u76 Z501 76)⟩,⟨(R u29 Z1470 29),Z5230,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,(R (R Z5848 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3029,Z6819,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4547,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1604,Z5472,Z1604,Z1604⟩,⟨(R u109 Z2364 109),Z6080,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z7039,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z7284,(R u1 Z89 1)⟩,⟨Z1145,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1145,Z1145⟩,⟨(R Z1865 u108 108),Z5651,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6370,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z343,Z3795,Z7557,Z343⟩,⟨Z1353,Z5122,Z1353,Z1353⟩,⟨Z2045,Z5772,Z2045,Z2045⟩,⟨(R u113 Z2928 113),Z6594,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4207,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z5270,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2254 44),(R (R Z5869 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3048,Z6844,Z3048,Z3048⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4604,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z6130,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3280 64),Z7089,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7343,Z141⟩,⟨(R u83 Z1186 83),(R Z4842 u72 72),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1936,Z5699,Z1936,Z1936⟩,⟨(R (R Z2680 u84 84) u120 120),Z6470,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z372,Z3852,Z7658,Z372⟩,⟨(R u83 Z1395 83),Z5155,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u109 Z2122 109),Z5801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2976,Z6662,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4356 u56 56) u120 120),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1510 29),Z5295,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z5990,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3068 44),Z6893,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4647 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u49 Z2496 49),Z6186,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3341,Z7129,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7205,(R u65 Z25 65)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨(R u44 Z1820 44),Z5579,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2526 49),Z6246,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3675,Z7507,Z262⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4880 u72 72) u103 103),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1969,(R Z5731 u103 103),Z1969,Z1969⟩,⟨Z2770,Z6518,Z2770,Z2770⟩⟩,⟨⟨(R Z482 u12 12),(R Z4007 u72 72),Z7735,(R Z482 u12 12)⟩,⟨Z1440,Z5212,Z1440,Z1440⟩,⟨Z2189,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2189,Z2189⟩,⟨Z3006,Z6736,Z3006,Z3006⟩⟩,⟨⟨Z741,Z4491,Z741,Z741⟩,⟨(R u29 Z1568 29),Z5440,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z6046,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6986,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,Z7248,(R u65 Z62 65)⟩,⟨Z1133,(R Z4775 u72 72),Z1133,Z1133⟩,⟨(R u44 Z1836 44),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2558 113),Z6282,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z298,Z3732,Z7531,Z298⟩,⟨Z1329,(R (R Z5069 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2000,Z5752,Z2000,Z2000⟩,⟨Z2828,Z6560,Z2828,Z2828⟩⟩,⟨⟨Z524,Z4132,Z7844,Z524⟩,⟨(R u29 Z1476 29),Z5242,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2237 u108 108),Z5855,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3033,Z6824,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4560 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5477 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2384 45),Z6090,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3259 u128 128),Z7048,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,Z7310,(R u1 Z101 1)⟩,⟨Z1158,(R Z4815 u72 72),Z1158,Z1158⟩,⟨(R Z1869 u108 108),Z5666,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2615 113),Z6384,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3816,Z7634,(R (R Z350 u72 72) u103 103)⟩,⟨Z1357,Z5133,Z1357,Z1357⟩,⟨Z2067,(R (R Z5783 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2942,Z6610,Z2942,Z2942⟩⟩,⟨⟨Z557,Z4232,Z557,Z557⟩,⟨(R u93 Z1497 93),Z5282,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5956,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3052,Z6850,Z3052,Z3052⟩⟩,⟨⟨(R u83 Z979 83),Z4615,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1733,(R (R Z5505 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u44 Z2446 44),Z6138,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3319,Z7108,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3620,Z7351,(R Z163 u12 12)⟩,⟨Z1198,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1198,Z1198⟩,⟨Z1945,(R (R Z5703 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u49 Z2694 49),Z6478,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3857,Z7680,(R Z378 u16 16)⟩,⟨Z1402,(R (R Z5161 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u44 Z2150 44),Z5810,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2984,Z6674,Z2984,Z2984⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4379,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3072 44),Z6905,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u20 Z1008 20),Z4652,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1770,Z5541,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6194,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,Z7137,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7161,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z4667,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,Z5550,Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6204,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7362,(R u1 Z195 1)⟩,⟨(R u20 Z1206 20),(R Z4861 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1951,Z5718,Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z6488,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7694,(R u65 Z440 65)⟩,⟨Z1414,(R (R Z5174 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2170,Z5816,Z2170,Z2170⟩,⟨Z2989,Z6684,Z2989,Z2989⟩⟩,⟨⟨Z671,Z4419,Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6947,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3430,Z7227,(R (R u65 Z34 65) u81 81)⟩,⟨Z1114,(R (R Z4719 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z281,Z3688,Z7513,Z281⟩,⟨(R u93 Z1287 93),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R Z2781 u120 120),Z6535,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4019 u72 72) u103 103),Z7756,(R u76 Z489 76)⟩,⟨(R u76 Z1449 76),Z5219,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2197 44),(R (R Z5839 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3020,Z6742,Z3020,Z3020⟩⟩,⟨⟨Z750,Z4527,Z750,Z750⟩,⟨(R u93 Z1583 93),Z5458,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z6062,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6993,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,Z7259,(R u65 Z67 65)⟩,⟨Z1138,(R Z4799 u72 72),Z1138,Z1138⟩,⟨Z1850,(R (R Z5643 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6356,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z309,Z3756,Z7540,Z309⟩,⟨Z1341,(R Z5094 u103 103),Z1341,Z1341⟩,⟨Z2032,(R Z5762 u103 103),Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u120 120),Z6578,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4160 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z5257,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2243 44),Z5861,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3041,Z6831,Z3041,Z3041⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4576 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1654 u128 128),Z5488,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2396 45),Z6106,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3267 64),Z7064,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7318,(R u65 Z118 65)⟩,⟨(R Z1173 u19 19),(R Z4825 u72 72),(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u109 Z1905 109),(R Z5681 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,Z6452,Z2662,Z2662⟩⟩,⟨⟨Z357,Z3824,Z7641,Z357⟩,⟨(R Z1381 u19 19),(R (R Z5144 u56 56) u120 120),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u45 Z2084 45),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z594 76),Z4251,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),Z5966,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6858,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R (R u83 (R Z985 u81 81) 83) u84 84),(R Z4627 u103 103),(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84)⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨(R (R Z2482 u108 108) u128 128),Z6154,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3392,Z7178,(R u1 Z15 1)⟩,⟨(R u93 Z1083 93),Z4683,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),(R Z5561 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6216,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7386,(R u65 Z227 65)⟩,⟨(R u20 Z1213 20),(R Z4869 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1957,Z5722,Z1957,Z1957⟩,⟨Z2743,Z6500,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z452 65),Z3884,Z7703,(R u65 Z452 65)⟩,⟨Z1420,Z5184,Z1420,Z1420⟩,⟨Z2182,(R Z5823 u103 103),Z2182,Z2182⟩,⟨Z2994,Z6704,Z2994,Z2994⟩⟩,⟨⟨Z696,Z4452,Z696,Z696⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨(R (R Z3103 u108 108) u128 128),Z6953,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,Z7232,(R u1 Z38 1)⟩,⟨Z1119,Z4731,Z1119,Z1119⟩,⟨(R u44 Z1829 44),(R (R Z5604 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2551 113),Z6263,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z3707,Z7519,Z291⟩,⟨Z1307,(R Z4897 u72 72),Z1307,Z1307⟩,⟨Z1984,Z5744,Z1984,Z1984⟩,⟨Z2785,Z6546,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z498 76),(R Z4031 u72 72),Z7774,(R u76 Z498 76)⟩,⟨(R u76 Z1458 76),Z5225,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2209,(R (R Z5843 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3025,Z6798,Z3025,Z3025⟩⟩,⟨⟨Z776,(R (R Z4539 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5466,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),Z6070,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,Z7013,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7278,(R u65 Z71 65)⟩,⟨Z1142,(R (R Z4805 u72 72) u103 103),Z1142,Z1142⟩,⟨Z1857,(R (R Z5648 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6366,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z322,Z3773,Z7544,Z322⟩,⟨Z1347,Z5099,Z1347,Z1347⟩,⟨Z2039,Z5768,Z2039,Z2039⟩,⟨(R u49 Z2895 49),Z6586,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4176 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2248 44),Z5866,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3045,Z6840,Z3045,Z3045⟩⟩,⟨⟨Z927,(R Z4591 u103 103),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6123,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3274 64),Z7085,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3591,Z7335,(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1180 83),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1925,(R (R Z5694 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2677 u84 84) u120 120),Z6460,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z365,Z3847,Z7648,Z365⟩,⟨(R u83 Z1388 83),Z5148,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u109 Z2115 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4345,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1506 29),Z5292,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z5984,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6876,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4639 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1756,(R Z5534 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6162,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3335,Z7125,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z7183,(R u65 Z21 65)⟩,⟨Z1098,(R (R Z4695 u56 56) u120 120),Z1098,Z1098⟩,⟨(R Z1817 u103 103),(R (R Z5573 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z251,Z3661,Z7503,Z251⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4876 u72 72) u103 103),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1966,(R Z5727 u103 103),Z1966,Z1966⟩,⟨(R Z2757 u56 56),Z6512,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,(R Z3992 u72 72),Z7724,Z466⟩,⟨(R u20 Z1428 20),(R (R Z5188 u56 56) u120 120),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R Z2186 u108 108),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,Z6723,Z2998,Z2998⟩⟩,⟨⟨Z714,Z4471,Z714,Z714⟩,⟨(R u29 Z1565 29),Z5437,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z6032,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6974,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7242,(R u1 Z43 1)⟩,⟨Z1127,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1127,Z1127⟩,⟨(R u44 Z1833 44),Z5622,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2555 113),Z6274,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3726,Z7525,(R Z295 u72 72)⟩,⟨Z1323,(R Z4902 u72 72),Z1323,Z1323⟩,⟨Z1996,(R (R Z5748 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2809 u56 56),Z6554,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z504,(R (R (R Z4036 u56 56) u72 72) u120 120),Z7809,Z504⟩,⟨(R u29 Z1472 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,(R (R Z5849 u56 56) u120 120),Z2232,Z2232⟩,⟨Z3030,Z6820,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4551,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1606,(R Z5473 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z6082,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3254,Z7041,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z7285,(R u1 Z90 1)⟩,⟨Z1146,(R Z4810 u72 72),Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z5658,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2612 113),Z6372,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3799,Z7558,(R Z347 u72 72)⟩,⟨Z1354,(R (R Z5123 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2048,(R (R Z5775 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2933 113),Z6596,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4227,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2256 44),(R (R Z5870 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3049,Z6845,Z3049,Z3049⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4607 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z6132,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3283 64),Z7091,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3615,Z7344,(R u20 Z147 20)⟩,⟨(R u83 Z1187 83),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨Z2681,Z6472,Z2681,Z2681⟩⟩,⟨⟨(R Z374 u16 16),Z3854,Z7661,(R Z374 u16 16)⟩,⟨Z1396,(R Z5157 u103 103),Z1396,Z1396⟩,⟨Z2133,(R (R Z5803 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4359,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1527 93),Z5297,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6895,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4648 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1762,(R (R Z5538 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2497 49),Z6188,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,Z7206,(R u65 Z27 65)⟩,⟨Z1107,(R (R Z4711 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1821,Z5580,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6248,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3679,Z7508,Z263⟩,⟨Z1254,(R (R Z4882 u72 72) u103 103),Z1254,Z1254⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨Z2777,Z6520,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u12 12),(R Z4009 u72 72),Z7737,(R Z483 u12 12)⟩,⟨(R u76 Z1442 76),Z5213,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2191 44),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3009,Z6737,Z3009,Z3009⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4499 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5445,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2337 45),Z6054,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7249,(R u65 Z63 65)⟩,⟨Z1134,(R Z4777 u72 72),Z1134,Z1134⟩,⟨(R u44 Z1838 44),(R Z5629 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2574,Z6284,Z2574,Z2574⟩⟩,⟨⟨(R Z299 u72 72),Z3733,Z7533,(R Z299 u72 72)⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨Z2001,Z5754,Z2001,Z2001⟩,⟨Z2831,Z6562,Z2831,Z2831⟩⟩,⟨⟨Z525,Z4147,Z7846,Z525⟩,⟨(R u29 Z1477 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2238 u108 108),(R (R Z5857 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3034,Z6826,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4561,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1640 80),Z5478,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2385 45),Z6092,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3260 u128 128),Z7054,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,Z7311,(R u1 Z103 1)⟩,⟨(R Z1169 u19 19),(R Z4819 u72 72),(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨(R Z1870 u108 108),(R (R Z5668 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6386,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3818,Z7635,(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,(R (R Z5134 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5784 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2946,Z6612,Z2946,Z2946⟩⟩,⟨⟨Z558,(R (R Z4239 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1498 93),Z5284,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5958,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u64 Z3053 64),Z6852,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u83 Z980 83),Z4619,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1734,Z5511,Z1734,Z1734⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6140,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3320,Z7110,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3632,Z7353,(R u76 Z176 76)⟩,⟨Z1201,(R Z4856 u72 72),Z1201,Z1201⟩,⟨Z1946,(R (R Z5704 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z6480,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3861,Z7688,(R Z379 u16 16)⟩,⟨(R u83 Z1404 83),Z5162,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u44 Z2151 44),(R (R Z5811 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2985,Z6676,Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4391 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5304,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z6906,Z3080,Z3080⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4659 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1782,Z5544,Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6196,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7139,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7165,(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),Z4668,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,(R (R Z5555 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6210,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,Z7364,(R u1 Z207 1)⟩,⟨(R u20 Z1207 20),(R Z4863 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1953,Z5719,Z1953,Z1953⟩,⟨Z2731,Z6494,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z3879,Z7699,(R u65 Z441 65)⟩,⟨(R u20 Z1415 20),Z5178,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2171,(R Z5817 u103 103),Z2171,Z2171⟩,⟨Z2990,Z6692,Z2990,Z2990⟩⟩,⟨⟨(R Z692 u16 16),(R Z4440 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1552,(R (R Z5309 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3100 u128 128),Z6948,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7228,Z35⟩,⟨Z1116,(R (R Z4720 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u44 Z1826 44),(R (R Z5594 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3689,Z7514,Z282⟩,⟨(R u93 Z1292 93),(R Z4891 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R (R Z5739 u56 56) u120 120),Z1976,Z1976⟩,⟨(R Z2782 u120 120),Z6536,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z495,(R (R Z4020 u72 72) u103 103),Z7760,Z495⟩,⟨(R u76 Z1451 76),Z5220,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2198 44),Z5840,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3022,Z6758,Z3022,Z3022⟩⟩,⟨⟨(R u80 Z755 80),Z4528,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),Z6064,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z6995,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z7266,(R u65 Z68 65)⟩,⟨Z1139,(R Z4802 u72 72),Z1139,Z1139⟩,⟨Z1851,Z5645,Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z310,Z3763,Z7541,Z310⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨Z2034,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2034,Z2034⟩,⟨(R (R Z2838 u103 103) u120 120),Z6580,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z4165,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5260 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2244 44),(R (R Z5863 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3042,Z6834,Z3042,Z3042⟩⟩,⟨⟨(R u20 Z897 20),Z4583,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z6108,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3268 64),Z7066,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7332,(R u65 Z125 65)⟩,⟨(R u83 Z1175 83),(R Z4828 u72 72),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u109 Z1906 109),(R Z5682 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2668,Z6454,Z2668,Z2668⟩⟩,⟨⟨Z359,Z3825,Z7643,Z359⟩,⟨(R Z1382 u19 19),Z5145,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u45 Z2095 45),(R Z5793 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2967,Z6622,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4252,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1503 29),(R Z5289 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2300 45),Z5968,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3060 44),Z6861,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R (R Z4635 u56 56) u103 103) u120 120),(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84)⟩,⟨Z1751,Z5527,Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z7119,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z7179,(R u1 Z18 1)⟩,⟨(R Z1091 u81 81),Z4689,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1813 u103 103),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,Z7390,(R u65 Z233 65)⟩,⟨Z1215,(R Z4871 u72 72),Z1215,Z1215⟩,⟨Z1962,Z5724,Z1962,Z1962⟩,⟨Z2754,Z6502,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3885,Z7706,Z455⟩,⟨(R u20 Z1422 20),Z5185,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R Z2183 u108 108),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z6713,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4455 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z6022,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6955,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7235,(R u1 Z39 1)⟩,⟨Z1121,(R Z4758 u72 72),Z1121,Z1121⟩,⟨Z1830,Z5608,Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6264,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3715,Z7520,Z292⟩,⟨Z1315,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1315,Z1315⟩,⟨Z1986,Z5745,Z1986,Z1986⟩,⟨(R Z2786 u120 120),Z6548,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4032 u72 72),Z7785,(R u76 Z499 76)⟩,⟨(R Z1461 u84 84),Z5228,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2215,Z5846,Z2215,Z2215⟩,⟨Z3026,Z6801,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4540 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1594 93),Z5467,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),Z6072,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,Z7029,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3530,Z7279,Z87⟩,⟨Z1143,(R Z4807 u72 72),Z1143,Z1143⟩,⟨Z1860,(R (R Z5649 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6367,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z323,Z3793,Z7552,Z323⟩,⟨Z1348,(R (R Z5111 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2041,(R (R Z5770 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z6588,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z543 76),Z4183,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1491 93),Z5265,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2250 44),Z5867,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3046,Z6842,Z3046,Z3046⟩⟩,⟨⟨Z928,Z4593,Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5499 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z6124,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3276 64),Z7086,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7337,(R u65 Z129 65)⟩,⟨(R u83 Z1181 83),(R Z4835 u72 72),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1930,Z5697,Z1930,Z1930⟩,⟨(R Z2678 u84 84),Z6462,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z366,Z3848,Z7652,Z366⟩,⟨(R u83 Z1391 83),Z5150,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u109 Z2116 109),Z5799,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2973,Z6658,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4348,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1507 29),Z5293,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z5986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3066 44),Z6887,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4643 u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨(R u49 Z2494 49),Z6170,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,Z7126,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z7203,(R u65 Z23 65)⟩,⟨Z1101,(R (R Z4696 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1818,(R (R Z5577 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6226,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z255,Z3671,Z7504,Z255⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4877 u72 72) u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1967,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1967,Z1967⟩,⟨Z2768,Z6514,Z2768,Z2768⟩⟩,⟨⟨Z478,(R Z3995 u72 72),Z7725,Z478⟩,⟨(R u20 Z1431 20),(R (R Z5189 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2187,(R Z5829 u103 103),Z2187,Z2187⟩,⟨Z2999,Z6725,Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4483 u103 103),Z722,Z722⟩,⟨(R u29 Z1566 29),Z5438,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6034,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6982,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7243,(R u1 Z44 1)⟩,⟨Z1128,(R Z4765 u72 72),Z1128,Z1128⟩,⟨Z1834,(R Z5626 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6276,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3729,Z7526,(R Z296 u72 72)⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨Z1998,(R (R Z5749 u56 56) u120 120),Z1998,Z1998⟩,⟨(R Z2810 u56 56),Z6556,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z510,(R Z4043 u72 72),Z7810,Z510⟩,⟨(R u29 Z1473 29),Z5232,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z5850,Z2235,Z2235⟩,⟨Z3031,Z6821,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4553,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u64 Z1624 64),Z5474,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨Z3255,Z7042,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7308,(R u1 Z92 1)⟩,⟨Z1147,(R Z4811 u72 72),Z1147,Z1147⟩,⟨Z1867,(R (R Z5659 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6378,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3811,Z7559,(R (R Z348 u72 72) u103 103)⟩,⟨Z1355,Z5124,Z1355,Z1355⟩,⟨(R Z2053 u56 56),(R (R Z5779 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2934 113),Z6606,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4229,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),(R Z5277 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2259 44),(R (R Z5871 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3050,Z6846,Z3050,Z3050⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4608 u56 56) u120 120),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1712,(R (R Z5503 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2435,Z6134,Z2435,Z2435⟩,⟨Z3317,Z7093,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3616,Z7345,(R u20 Z153 20)⟩,⟨(R u83 Z1192 83),(R Z4846 u72 72),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6474,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3855,Z7665,(R Z375 u16 16)⟩,⟨(R u83 Z1400 83),Z5158,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2136,(R (R Z5807 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2979,Z6666,Z2979,Z2979⟩⟩,⟨⟨Z618,Z4363,Z618,Z618⟩,⟨(R u93 Z1528 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3070 64),Z6899,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 Z1006 20),Z4649,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1763,Z5539,Z1763,Z1763⟩,⟨(R u49 Z2498 49),Z6190,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,Z7207,(R u65 Z28 65)⟩,⟨Z1108,(R (R Z4712 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1822,(R (R Z5581 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6250,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3680,Z7509,Z267⟩,⟨(R u29 Z1255 29),(R Z4884 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5733,Z1972,Z1972⟩,⟨Z2778,Z6524,Z2778,Z2778⟩⟩,⟨⟨(R Z485 u12 12),(R Z4012 u72 72),Z7742,(R Z485 u12 12)⟩,⟨Z1443,Z5216,Z1443,Z1443⟩,⟨(R u44 Z2192 44),(R Z5835 u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3012,Z6738,Z3012,Z3012⟩⟩,⟨⟨(R Z746 u16 16),Z4519,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),Z6057,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3169 64),Z6988,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7251,(R u65 Z64 65)⟩,⟨Z1135,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1135,Z1135⟩,⟨Z1845,(R (R Z5634 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2575,Z6286,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3735,Z7534,Z300⟩,⟨Z1332,Z5072,Z1332,Z1332⟩,⟨Z2002,Z5755,Z2002,Z2002⟩,⟨(R (R Z2834 u103 103) u120 120),Z6564,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,⟨(R u29 Z1483 29),Z5252,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2239 u108 108),(R (R Z5858 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3035,Z6827,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1643,Z5480,Z1643,Z1643⟩,⟨(R u45 Z2386 45),Z6094,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3261 u128 128),Z7057,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,Z7312,(R u65 Z115 65)⟩,⟨(R Z1170 u19 19),(R Z4820 u72 72),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6390,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3821,Z7637,(R Z352 u103 103)⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5785 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2947,Z6614,Z2947,Z2947⟩⟩,⟨⟨Z564,(R (R Z4240 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1499 93),(R Z5285 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5960,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3054,Z6853,Z3054,Z3054⟩⟩,⟨⟨(R u83 Z981 83),(R Z4623 u103 103),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6146,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3633,Z7356,(R u76 Z182 76)⟩,⟨(R u20 Z1202 20),(R Z4858 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1947,(R (R Z5713 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z6482,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3866,Z7689,Z406⟩,⟨(R u83 Z1406 83),(R Z5167 u103 103),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u44 Z2152 44),(R (R Z5812 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,Z6678,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4407 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5305,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3082,Z6912,Z3082,Z3082⟩⟩,⟨⟨(R u20 (R Z1014 u19 19) 20),(R (R Z4660 u56 56) u120 120),(R u20 (R Z1014 u19 19) 20),(R u20 (R Z1014 u19 19) 20)⟩,⟨Z1783,Z5545,Z1783,Z1783⟩,⟨(R u113 Z2507 113),Z6198,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7141,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38425 ok38425)
