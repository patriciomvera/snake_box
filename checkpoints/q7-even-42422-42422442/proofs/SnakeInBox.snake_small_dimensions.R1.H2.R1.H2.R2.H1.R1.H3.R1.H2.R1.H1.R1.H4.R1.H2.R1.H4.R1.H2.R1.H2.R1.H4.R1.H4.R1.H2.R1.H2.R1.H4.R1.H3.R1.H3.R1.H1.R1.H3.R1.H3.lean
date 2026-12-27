import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s38572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555359906676926) (lf 6124994649384040972300) (lf 57349)) (node (lf 99517413499013) (lf 864785697394393132) (lf 8560262136579375169606) (lf 99517413499013)) (node (lf 125908377247941) (lf 9371756724247253647390) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 1130538755527983112) (lf 8523604055) (lf 8523604055))) (node (node (lf 13355901063) (lf 3326245) (lf 7231862345302922264590) (lf 13355901063)) (node (lf 61026049777679) (lf 1144019866924638272) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 7084369475098456277038) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 137999715794980) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 3539285) (lf 8560027923010472411158) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1144052854756982908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 7822320307239519846454) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091597) (lf 1130537661385048152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056275651919880) (lf 94562496643088) (lf 1098968476817162276) (lf 1261056275651919880)) (node (lf 8389140541) (lf 7084324429206577840156) (lf 8389140541) (lf 8389140541)) (node (lf 6510288983) (lf 139651667968076) (lf 6510288983) (lf 6510288983)) (node (lf 13724904574675183108148) (lf 6789149491433807593480) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597575) (lf 3219847) (lf 8707601870102859120652) (lf 1597575)) (node (lf 1908903) (lf 1135001675037114412) (lf 1071986461069115472) (lf 1908903)) (node (lf 15503794375) (lf 9371954882630858309662) (lf 15503794375) (lf 15503794375)) (node (lf 15101321433) (lf 1130533258238197772) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624270987) (lf 3391797) (lf 9076861011850404134926) (lf 13624270987)) (node (lf 12953444525) (lf 954875282128011340) (lf 12953444525) (lf 12953444525)) (node (lf 100344827885064449117683724) (lf 7896161322331974303790) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 1130512370469748792) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704687637) (lf 3440993) (lf 882787995705966614) (lf 5704687637)) (node (lf 135802505322663) (lf 783720896249823248) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007239381) (lf 131953610063926) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438324271) (lf 1130538762373087342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164998020038606860) (lf 138546787147792) (lf 1071947978161913894) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 7379508363183486566428) (lf 16980091037) (lf 16980091037)) (node (lf 761939) (lf 9372026971011221946454) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 882782498147827724) (lf 4630683653)) (node (lf 3020251147) (lf 1135002771931029550) (lf 3020251147) (lf 3020251147)) (node (lf 57729259986953) (lf 7084369473998944649260) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1130522263658627092) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3522881) (lf 7231952420594004721684) (lf 774704907278172292)) (node (lf 12148170899) (lf 1008922877850550356) (lf 12148170899) (lf 12148170899)) (node (lf 13624729743) (lf 100067638165556) (lf 13624729743) (lf 13624729743)) (node (lf 15638257865) (lf 972885277557686299) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080563219) (lf 3244399) (lf 9076843001849941131286) (lf 2080563219)) (node (lf 12953526455) (lf 864791188308672528) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003847) (lf 117660629778496) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114718383) (lf 5534662808028219293704) (lf 17114718383) (lf 17114718383))) (node (node (lf 14966579351) (lf 918820090991370268) (lf 972878680488017976) (lf 14966579351)) (node (lf 12819292335) (lf 7527172387765978988572) (lf 12819292335) (lf 12819292335)) (node (lf 1826971) (lf 698136016694919176) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 1107960283043332104) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 9076770938758344933388) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 900825483422752832) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 116559775957036) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 82471627128854) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3457353) (lf 1062930883168305172) (lf 11745222795)) (node (lf 101716973740181) (lf 1135030259721961539) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 117659824472116) (lf 53331750395921) (lf 53331750395921)) (node (lf 59930564993069) (lf 1130534361642156102) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 963857191810515078) (lf 3449251) (lf 8560118002699601379364) (lf 963857191810515078)) (node (lf 2056381) (lf 1144026463994478608) (lf 2056381) (lf 2056381)) (node (lf 135804250415255) (lf 9371954905720602493000) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194345) (lf 6124994647185017716744) (lf 16175194345) (lf 16175194345))) (node (node (lf 352291) (lf 810734798842003486) (lf 1098986069003206724) (lf 352291)) (node (lf 680003) (lf 9371909845535072895004) (lf 680003) (lf 680003)) (node (lf 6241755165) (lf 891797947497889800) (lf 6241755165) (lf 6241755165)) (node (lf 114852565098911132447113276) (lf 6789041407241773760524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548871) (lf 8523849793) (lf 675616915288408076) (lf 548871)) (node (lf 10846928735012479320070) (lf 918828887084392492) (lf 8707908146763358076998) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 105563719991326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 828739305504964620) (lf 1843423) (lf 1843423))) (node (node (lf 1140924421) (lf 3260711) (lf 8560027918612425900046) (lf 1140924421)) (node (lf 11142328850567594852366) (lf 954873077803057219) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3473751) (lf 7231871356900223533078) (lf 14161191059)) (node (lf 65424767508519) (lf 819740897712504848) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 9298077847537477845046) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 105557613084688) (lf 8707908128071660404772) (lf 1269787)) (node (lf 4094009373) (lf 94568469331996) (lf 4094009373) (lf 4094009373)) (node (lf 6510288969) (lf 8855446078252865290324) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 8707610875103090622472) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1335443) (lf 3326211) (lf 6789149493632830849036) (lf 1335443)) (node (lf 1515685) (lf 864786790463569966) (lf 8707908156658962727000) (lf 1515685)) (node (lf 15503777927) (lf 7895990184446622285868) (lf 15503777927) (lf 15503777927)) (node (lf 876645) (lf 1130504671069667342) (lf 876645) (lf 876645))) (node (node (lf 24740152582155) (lf 3424567) (lf 8707538824106122330132) (lf 24740152582155)) (node (lf 1581229) (lf 1008918473160097859) (lf 1581229) (lf 1581229)) (node (lf 130305886871749) (lf 9371900848231422787630) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 1130531062167699512) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 3162467) (lf 891795194960723990) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 11543085072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 109964048269376) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735787) (lf 5534653800828964536328) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832345237) (lf 774708756574732316) (lf 9076861025044543668262) (lf 14832345237)) (node (lf 4362592303) (lf 9297969746852769595420) (lf 4362592303) (lf 4362592303)) (node (lf 1007711) (lf 131956428636256) (lf 1007711) (lf 1007711)) (node (lf 65427854778423) (lf 9076680864566774104072) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 7969885229540465754124) (lf 11074084997)) (node (lf 11745468587) (lf 900827139937992756) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 7896071249239915102252) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 8707691946493453205524) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 1135023662652096579) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 105565196386356) (lf 16040648847) (lf 16040648847)) (node (lf 16175145161) (lf 1130531062973005892) (lf 16175145161) (lf 16175145161))) (node (node (lf 5838659591) (lf 3482023) (lf 6789149506826970382372) (lf 5838659591)) (node (lf 499763) (lf 954868679756480528) (lf 499763) (lf 499763)) (node (lf 103366625961301253300994070) (lf 9371954901322555981888) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211053) (lf 8707502788712033533960) (lf 7584211053) (lf 7584211053))) (node (node (lf 12953313437) (lf 1008892084880957468) (lf 1107986671322398776) (lf 12953313437)) (node (lf 17114325167) (lf 7822338307344378200092) (lf 17114325167) (lf 17114325167)) (node (lf 2056395) (lf 698140414741495816) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 9076770936559321677832) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 5534689832924518449166) (lf 4764852231)) (node (lf 130303739125901) (lf 963875879145463872) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 8855446056262632734764) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 1130533258909286422) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3244363) (lf 9002983966861419020308) (lf 11745353871)) (node (lf 134702322573461) (lf 16107724912) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192721) (lf 9298167918430513791028) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792233005) (lf 129752774836304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 7305793448880598712356) (lf 7896026205551422750854)) (node (lf 2056383) (lf 14362001424) (lf 2056383) (lf 2056383)) (node (lf 122609976533143) (lf 138551887888456) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 675614716265152520) (lf 7986913395) (lf 7986913395))) (node (node (lf 1466531) (lf 900806791725080606) (lf 8781623064364780814404) (lf 1466531)) (node (lf 1728707) (lf 9298239962830412316700) (lf 1728707) (lf 1728707)) (node (lf 16980386013) (lf 972852292208517128) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 5534689831825006821388) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1106053) (lf 8389533793) (lf 9076473701182937939980) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1008900880973979692) (lf 1044953867785797712) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 112160789856286) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1130511268005314572) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004101) (lf 3391789) (lf 8560036925811680657422) (lf 13490004101)) (node (lf 11745419407) (lf 1080973874818842696) (lf 11745419407) (lf 11745419407)) (node (lf 42336231399437) (lf 9371810776238875213870) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 1130522264866586662) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7231952421693516349462) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1080949679992307728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 116560447045686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167084) (lf 1130534364192292972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1286299) (lf 116553870237712) (lf 7231952430489609371686) (lf 1286299)) (node (lf 12953559213) (lf 7527055294175667142684) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 138552693194836) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664330421) (lf 828737103596027912) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7231952416195958210572) (lf 872488965)) (node (lf 15637717129) (lf 1008901980485435427) (lf 9003074085033454960744) (lf 15637717129)) (node (lf 48933166964805) (lf 7084360466799689891884) (lf 48933166964805) (lf 48933166964805)) (node (lf 942183) (lf 1062934733740933134) (lf 942183) (lf 942183))) (node (node (lf 42334217707533) (lf 3506491) (lf 7231862348601457147924) (lf 42334217707533)) (node (lf 131954281660588) (lf 1080976073842098252) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886822541) (lf 8855446057362144362542) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 1130537659237564472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283269) (lf 3211625) (lf 9076689879462610255894) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1008901980485435408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 112163071557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114734831) (lf 7231754255613330292744) (lf 17114734831) (lf 17114734831))) (node (node (lf 8117414155484147122316) (lf 783712101566103580) (lf 8707746009480191049784) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7379562406379015110684) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 139653010145376) (lf 1827037) (lf 1827037)) (node (lf 140204310421719) (lf 8707754990291166740488) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 1044912086343876620) (lf 13221601413)) (node (lf 15772016811) (lf 1080962877555081268) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 9371810775139363586092) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 738675561106538518) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204103) (lf 3162439) (lf 8560172037099036901396) (lf 17043571204103)) (node (lf 29140480991253) (lf 1135024762163740739) (lf 29140480991253) (lf 29140480991253)) (node (lf 130855441318030) (lf 109963242962996) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040960235) (lf 108862053679174) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 3277173) (lf 7969741127546529169444) (lf 100615985488019)) (node (lf 516139) (lf 1144019866924613648) (lf 516139) (lf 516139)) (node (lf 103367511432038389123694614) (lf 139650862661696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211025) (lf 6124985639985762959368) (lf 7584211025) (lf 7584211025))) (node (node (lf 12886196380) (lf 10940022812) (lf 7969885260326791331908) (lf 12886196380)) (node (lf 4362592313) (lf 9298077833243826683932) (lf 4362592313) (lf 4362592313)) (node (lf 6510321749) (lf 747682759421771784) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 9076842994153359736840) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 6051207674188580175886) (lf 9597689991)) (node (lf 15906218125) (lf 1080969471201927232) (lf 15906218125) (lf 15906218125)) (node (lf 972888033719779464) (lf 131952938975276) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443580645) (lf 747687708499165220) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 3457357) (lf 9076861015148939018260) (lf 44531361898505)) (node (lf 103915996881045) (lf 1144046257687216240) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078722576) (lf 138550545711156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057873101) (lf 135250333057104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825393673) (lf 3539325) (lf 891802891542118436) (lf 3825393673)) (node (lf 1400987) (lf 1135039055815114768) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571222) (lf 116561923440716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 9076473698983914684424) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773132750418740527108) (lf 1080950779504255006) (lf 9076843027138708570180) (lf 10773132750418740527108)) (node (lf 97926681115943860034904130) (lf 6641611579735509680158) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832803997) (lf 1130531058946473992) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 7231790286609372577804) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 1729450434148171840) (lf 7305649320498383061004) (lf 1597573)) (node (lf 1368229) (lf 1080971124496269356) (lf 1062977062656868432) (lf 1368229)) (node (lf 12027736542807803314182) (lf 9371909846634584522782) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114587295) (lf 137998105182220) (lf 17114587295) (lf 17114587295))) (node (node (lf 9597722763) (lf 3359023) (lf 8560181040999756775438) (lf 9597722763)) (node (lf 131403384971407) (lf 1135017070347386952) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 8265060175009817395246) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465171) (lf 3539291) (lf 8560117995003019984918) (lf 29139004465171)) (node (lf 101717107859607) (lf 819741997224149008) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 8855446061760190873654) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007367613317292) (lf 1108015261108060268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 131948912074768) (lf 8560172046994641551398) (lf 1286173)) (node (lf 12685058205) (lf 95667980976156) (lf 12685058205) (lf 12685058205)) (node (lf 119311374647496) (lf 9298167937122211463254) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513849524) (lf 9076626821371245559816) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 8707691942095406694412) (lf 1409392645)) (node (lf 15637880969) (lf 1080959575597277230) (lf 9076870070726705397868) (lf 15637880969)) (node (lf 57729796874311) (lf 8264952087519248678956) (lf 57729796874311) (lf 57729796874311)) (node (lf 942147) (lf 1130504671472320532) (lf 942147) (lf 942147))) (node (node (lf 112710479093899) (lf 3408193) (lf 8560027921910960783380) (lf 112710479093899)) (node (lf 7717953587) (lf 1135019264605519939) (lf 7717953587) (lf 7717953587)) (node (lf 1062970472097464460) (lf 131953073193006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1621357445551800392) (lf 1130512371275055172) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 954862087049461892) (lf 3342697) (lf 1107967979624726550) (lf 954862087049461892)) (node (lf 4362543159) (lf 1144009971319816208) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 116561118134336) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 8707493781512778776584) (lf 16040943791) (lf 16040943791))) (node (node (lf 10551960982613777399830) (lf 864776894858919964) (lf 8560181064089500958776) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 8855301932278463594524) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 139654889193596) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 1044909887320621064) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 1107962482066587660) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 963870381587324982) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 8265060173910305767468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 828744803063103510) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 8560181044298291658772) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 1080987068958376032) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 112162266251316) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 1044943975603830854) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532423) (lf 3252619) (lf 7231952429390097743908) (lf 118208171532423)) (node (lf 1564861) (lf 1135017065582231568) (lf 1564861) (lf 1564861)) (node (lf 122610110881991) (lf 117661166649416) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584161873) (lf 666607517010395144) (lf 7584161873) (lf 7584161873))) (node (node (lf 15033958558) (lf 1135014318951071772) (lf 9076689904751377694788) (lf 15033958558)) (node (lf 1581241) (lf 8855392004271011168284) (lf 1581241) (lf 1581241)) (node (lf 6241820749) (lf 882780298318929928) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 9076870015751124008968) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 8559964868217642598414) (lf 10134610055)) (node (lf 25841409253391) (lf 1135012670153392192) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296242312) (lf 139649520484396) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906676933) (lf 882795697320525860) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851340) (lf 3375445) (lf 7231862349700968775702) (lf 1225023080250851340)) (node (lf 9002857885867424759972) (lf 16913031292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 8265006136212335362102) (lf 16309199059) (lf 16309199059)) (node (lf 130307900154029) (lf 1062968266563715099) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5972860937) (lf 3244417) (lf 972867685371740196) (lf 5972860937)) (node (lf 1548349) (lf 1144052852273938448) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 123158993305676) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 738665111048454152) (lf 2007157) (lf 2007157))) (node (node (lf 12148121765) (lf 1134993975838007326) (lf 1044943972181082182) (lf 12148121765)) (node (lf 117111747322053) (lf 9371729702649489375262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1130534357481406472) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 8559955859918876213260) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 6789077436038792790028) (lf 90117)) (node (lf 8412526040113556504708) (lf 900814488306475052) (lf 8707836089169320017990) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 7527091324072197799966) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 698136016963354636) (lf 6376054815) (lf 6376054815))) (node (node (lf 13356032135) (lf 3162407) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 918844286085726280) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 7896026214343152943150) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1044925283906158628) (lf 1892455) (lf 1892455))) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 8781388851895389683734) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 1144052852273938499) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 109963377180726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091565) (lf 1130538760896692312) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261056277933637652) (lf 107213926793232) (lf 1107975676206120996) (lf 1261056277933637652)) (node (lf 4094074925) (lf 7895981168451274506268) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 8855401042256591503444) (lf 5973401673) (lf 5973401673)) (node (lf 112434676543674628493180980) (lf 7305658325498614562824) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1204363) (lf 3227907) (lf 8781388846397831544844) (lf 1204363)) (node (lf 12416508041) (lf 1135014320024813612) (lf 1099008059235991632) (lf 12416508041)) (node (lf 13490512007) (lf 131951999451166) (lf 13490512007) (lf 13490512007)) (node (lf 15101305049) (lf 1130534357749841932) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624500363) (lf 3424565) (lf 6051207677487115059220) (lf 13624500363)) (node (lf 1581231) (lf 954875276826345539) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 8265096203806836424750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 101165472284728) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3473761) (lf 8560172038198548529174) (lf 46732801187861)) (node (lf 135802505322647) (lf 819749693805658128) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237781) (lf 138550679928886) (lf 121510599237781) (lf 121510599237781)) (node (lf 13503584177088541573222) (lf 1130538762775740532) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 85837127663780156267462668) (lf 139646432993296) (lf 8707908129171172032550) (lf 85837127663780156267462668)) (node (lf 9298023808193998979228) (lf 7527082315773431414812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 761931) (lf 138552827412566) (lf 761931) (lf 761931)) (node (lf 69826975260759) (lf 8707745983091911983112) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 7969876222341210996748) (lf 4630814725)) (node (lf 7181017131) (lf 1144009973803499566) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852101) (lf 100067101294636) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163))) (node (node (lf 918820095354028164) (lf 3547567) (lf 7305739396888977145876) (lf 918820095354028164)) (node (lf 16308936883) (lf 1080980469741125716) (lf 16308936883) (lf 16308936883)) (node (lf 16040681615) (lf 7379562419573154644020) (lf 16040681615) (lf 16040681615)) (node (lf 132506789388489) (lf 972885279906660420) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5838659603) (lf 3285391) (lf 9076861016248450646038) (lf 5838659603)) (node (lf 12953526453) (lf 900819985864507408) (lf 12953526453) (lf 12953526453)) (node (lf 65427317907527) (lf 9298122889031309770816) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372026984762366017710) (lf 6789041405042750504968) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12819095695) (lf 954848888547205148) (lf 1044936275599687736) (lf 12819095695)) (node (lf 12819292319) (lf 7822320292945868685340) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 1130481580922486792) (lf 1728715) (lf 1728715)) (node (lf 1144050111280234678) (lf 8560262102494514708488) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 8781695091172493295628) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 900827140743299136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125705) (lf 8265105209906579554348) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258149) (lf 137998776270870) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3490121) (lf 1098959680724140052) (lf 96217938911367)) (node (lf 134702591025331) (lf 1144037459110920259) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418129) (lf 9371909858729212428340) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 1130538759688732742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419851410) (lf 3187075) (lf 8781478931584518651940) (lf 963870386419851410)) (node (lf 1564851) (lf 1080980466318344208) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 131954818023496) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177961) (lf 6789077433839769534472) (lf 16175177961) (lf 16175177961))) (node (node (lf 1351843) (lf 819741998096760862) (lf 1107993268392165444) (lf 1351843)) (node (lf 1614019) (lf 123155772080156) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 1130512367248523272) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 7231763265011608305676) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155659) (lf 8523751521) (lf 7969669056758351577100) (lf 155659)) (node (lf 10847144912193109418018) (lf 918841537910636588) (lf 9003056051943247773766) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 7896107270340352737310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114603743) (lf 1130504670935449612) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899086345) (lf 3309863) (lf 8781388847497343172622) (lf 4899086345)) (node (lf 11142328850567594819598) (lf 954873085252239432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921925) (lf 7527136368864564609070) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3490135) (lf 7305658333195195957270) (lf 12013723795)) (node (lf 30239992635415) (lf 900805692213133328) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 9371864823832450269238) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307497500845) (lf 1108013062084804712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 237595) (lf 109955995164688) (lf 8781695104366632828964) (lf 237595)) (node (lf 8389107757) (lf 9297933718055750565916) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438565960) (lf 123159530176596) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134706483601589) (lf 8781397851398063046664) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597587) (lf 3350935) (lf 747674509326467084) (lf 1597587)) (node (lf 1351817) (lf 900815593925050414) (lf 9076843038133824847960) (lf 1351817)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942181) (lf 85221681266702) (lf 942181) (lf 942181))) (node (node (lf 42333143932939) (lf 3359035) (lf 9076473705580984451092) (lf 42333143932939)) (node (lf 1974445) (lf 1008918479804039244) (lf 1974445) (lf 1974445)) (node (lf 112713566560397) (lf 8855401021365870575662) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 1062950677531951160) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 3309923) (lf 8560181045397803286550) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1135001672419213328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 9371846814931498893376) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194347) (lf 6051162634893771505672) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684861581) (lf 774704902311346204) (lf 7305793459875714990136) (lf 12684861581)) (node (lf 4362592287) (lf 7379517370382741323804) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 9298240000213807661152) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 891787498379329544) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 8560181039900245147660) (lf 13221568645)) (node (lf 11611234443) (lf 918833285130903604) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 8855301941074556616748) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1130534358286712852) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453707908) (lf 3260741) (lf 9002839851673342902292) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 1144030862041055299) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845455) (lf 9298023803242437673012) (lf 16040845455) (lf 16040845455)) (node (lf 1080992019110461640) (lf 1062957274601717828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5838921751) (lf 3178869) (lf 7231871364596804927524) (lf 5838921751)) (node (lf 499755) (lf 1080969471201902608) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 131954281152576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946257) (lf 9076437670186895654920) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15100797085) (lf 1008913529384468508) (lf 9076843020541638803512) (lf 15100797085)) (node (lf 17114325151) (lf 7896125283639350624284) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 1130485978969063432) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 8707908112678497615880) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 6051198666989325418510) (lf 2617434119)) (node (lf 11611185293) (lf 1008911880586788928) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 123156845821996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 1130534358420930582) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3375437) (lf 8707908119275567382548) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1135039058432458864) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 9371954894725486215220) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110016824881924623630630988) (lf 138004547862608) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675913) (lf 3416479) (lf 882795692287361060) (lf 1543675913)) (node (lf 1466539) (lf 15033171984) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 139651399532616) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 8559964864919107715080) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 963857187447791646) (lf 9076770969544670511172) (lf 1351717)) (node (lf 1613893) (lf 138548935098396) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 972862740790706184) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 6051198665889813790732) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 8389533761) (lf 6125057699778824273932) (lf 1138821)) (node (lf 12282355879) (lf 1008913530458210348) (lf 1062968266563715152) (lf 12282355879)) (node (lf 56630687899719) (lf 7896161313535881281566) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967038111) (lf 891789696731144204) (lf 14967038111) (lf 14967038111))) (node (node (lf 109960357789828) (lf 3457325) (lf 828740402130911246) (lf 109960357789828)) (node (lf 16040452263) (lf 13422362691) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140421) (lf 7896107279136445759534) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3391835) (lf 7305739397988488773654) (lf 1220629)) (node (lf 135802102669491) (lf 10469212176) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 8855401025763917086774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8855504637150434525356) (lf 1099008061853302892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302683) (lf 117653516083216) (lf 828753596270444582) (lf 1302683)) (node (lf 12953559197) (lf 7822203199355556839452) (lf 12953559197) (lf 12953559197)) (node (lf 123709622493385) (lf 139652204838996) (lf 123709622493385) (lf 123709622493385)) (node (lf 134705544077493) (lf 7969822176946659196936) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7305739392490930634764) (lf 1409359877)) (node (lf 1515657) (lf 1008901984982138926) (lf 9076861061328427384936) (lf 1515657)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 843843) (lf 698140415546802196) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3522875) (lf 7305649324896429572116) (lf 42334217805837)) (node (lf 1466419) (lf 13691543628) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 123156980039726) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1621357445551800420) (lf 1130538758749208632) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 810733704834072708) (lf 3228009) (lf 1044917583902015510) (lf 810733704834072708)) (node (lf 1515577) (lf 1080959575597105168) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 9298077853035035983936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735727) (lf 7305541231908302716936) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302559) (lf 810737553593761820) (lf 8781532985775163473976) (lf 1302559)) (node (lf 8523341879) (lf 7527136358968959959068) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 9372081019704308629600) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 9002902895471056437256) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 1062926485121794060) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 12080930868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 109962706092076) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 1130493676490096662) (lf 1925283) (lf 1925283))) (node (node (lf 25839664226311) (lf 3211591) (lf 9076680871163843870740) (lf 25839664226311)) (node (lf 64324987412517) (lf 1144031961552699459) (lf 64324987412517) (lf 64324987412517)) (node (lf 130856783528078) (lf 7822338320538517733428) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906726091) (lf 138001997496390) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 3309941) (lf 8560036937906308562980) (lf 118208171532435)) (node (lf 1007679) (lf 918844280247222288) (lf 1007679) (lf 1007679)) (node (lf 119311441748167) (lf 112163608428616) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584194665) (lf 6789068426640514777096) (lf 7584194665) (lf 7584194665))) (node (node (lf 15033680028) (lf 10469531676) (lf 8560181070686570725444) (lf 15033680028)) (node (lf 1441187619047702584) (lf 9371864809538799108124) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 1130494775062216712) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 8781713103371979554824) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 6789077437138304417806) (lf 10134560903)) (node (lf 130303739076749) (lf 12886237248) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 9298239971626505338924) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241477) (lf 1130494776941264932) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3539277) (lf 9076870022348193775636) (lf 44531361882121)) (node (lf 134702859460757) (lf 1144046255204073539) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 139650057355316) (lf 1728595) (lf 1728595)) (node (lf 132507057873069) (lf 138005219033168) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972877321) (lf 3359103) (lf 7969885242734605287460) (lf 5972877321)) (node (lf 2056363) (lf 1144046255204073488) (lf 2056363) (lf 2056363)) (node (lf 9076770979996205891734) (lf 117661435084876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348923200854310916) (lf 10940039198) (lf 9003074065242245660740) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 7822203200455068467230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 1062934733338279944) (lf 16980353229) (lf 16980353229)) (node (lf 8523800687) (lf 7305577262904345001996) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 738667310071709708) (lf 1138823)) (node (lf 11208532105) (lf 11544059948) (lf 1071984262045827152) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 8855446048566051340318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 972854491231772684) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3408175) (lf 1062927584633421838) (lf 11476770955)) (node (lf 131403384938639) (lf 1144024267454660680) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 112161863598126) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375))) (node (node (lf 3557007381) (lf 3318163) (lf 8707691947592964833302) (lf 3557007381)) (node (lf 135802102669463) (lf 900806791724777488) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 123157516910646) (lf 134704738771155) (lf 134704738771155)) (node (lf 1957999) (lf 1108015258960576620) (lf 1957999) (lf 1957999))) (node (node (lf 10478020865789331144716) (lf 1335312) (lf 891803991053746214) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 9297942725255005323292) (lf 16980091061) (lf 16980091061)) (node (lf 123159866687688) (lf 9371954913417183887446) (lf 123159866687688) (lf 123159866687688)) (node (lf 1103514964915290292) (lf 7305793433487435923464) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 8781478918390379118604) (lf 2483134469)) (node (lf 1044936279761125512) (lf 11678277678) (lf 9076897092324469669996) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 8855247897879028072492) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 882786895388696596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3440961) (lf 8781388850795878055956) (lf 95118293049477)) (node (lf 3691405331) (lf 1135019269370642508) (lf 3691405331) (lf 3691405331)) (node (lf 8707854107422429315212) (lf 138550143057966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621357445551784008) (lf 107757508788251) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7822230220957683957892) (lf 3195245) (lf 9076770944255903072278) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 864790088797028368) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 9371900858127027437632) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114718439) (lf 8781280757807751200776) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960982613777399822) (lf 900805692213452828) (lf 8707755016679445807160) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 105563585773596) (lf 12953575607) (lf 12953575607)) (node (lf 1827027) (lf 129752774959212) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 1062924286098538504) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1105927) (lf 3424537) (lf 8560262104693537964044) (lf 1105927)) (node (lf 11068316684945203691532) (lf 1008906383028650038) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125765) (lf 112161729380396) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 1130504671606538262) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3375433) (lf 8707754996888236507156) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 15033720928) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 9298077846437966217268) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023324234301610) (lf 1130531063107223622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 3277175) (lf 7305739405685070168100) (lf 118209782210711)) (node (lf 1548467) (lf 1008918473160097808) (lf 1548467) (lf 1548467)) (node (lf 122610110881943) (lf 9371909869724328706120) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 8559955857719852957704) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15033958556) (lf 1144003926019784732) (lf 972885277557784644) (lf 15033958556)) (node (lf 565315) (lf 116558702215196) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 882790748243132424) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 5460875833932270125068) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 9076473702282449567758) (lf 11208351879)) (node (lf 61026049810471) (lf 1135012667535679552) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 9372080991117006307372) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 891802896575283236) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250851336) (lf 3391829) (lf 7305649325995941199894) (lf 1225023080250851336)) (node (lf 9002857885867424759956) (lf 17046986878) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 105565330604086) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091621) (lf 1062968269717995608) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5973155861) (lf 85766403489808) (lf 1044925280483409956) (lf 5973155861)) (node (lf 4362575925) (lf 6420178592157042720796) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348821) (lf 9371954907919625748556) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 8560027915313891016712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15369347237) (lf 1144001175226966046) (lf 1062958370958999622) (lf 15369347237)) (node (lf 125907840344261) (lf 7084360459103108497438) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 1098963530357309448) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 8707529812508821061644) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 155653) (lf 8523849841) (lf 7231799293808627335180) (lf 155653)) (node (lf 1368103) (lf 900827139401121836) (lf 9002983994349209714758) (lf 1368103)) (node (lf 125907840311429) (lf 100066161770526) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523603999) (lf 1130494775330652172) (lf 8523603999) (lf 8523603999))) (node (node (lf 1122313) (lf 3211559) (lf 738668409583337486) (lf 1122313)) (node (lf 11142328850567594852390) (lf 918844280247222339) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925323) (lf 8264961095818015064110) (lf 1925323) (lf 1925323)) (node (lf 7449944167) (lf 1130531060825522212) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3408215) (lf 9002749780780306956310) (lf 10134659219)) (node (lf 31339772796967) (lf 783712100156669968) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 7896125297933001785398) (lf 1744981) (lf 1744981)) (node (lf 132507057627309) (lf 1062977065811017832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261056277933637640) (lf 98966985670672) (lf 8560262117887677497380) (lf 1261056277933637640)) (node (lf 4094074909) (lf 8264916049926136627228) (lf 4094074909) (lf 4094074909)) (node (lf 6510288981) (lf 117661971955796) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101521842143284) (lf 747672310303211528) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1335435) (lf 3293443) (lf 9002749775282748817420) (lf 1335435)) (node (lf 15637880999) (lf 1144008874291871788) (lf 1108015258624950352) (lf 15637880999)) (node (lf 15503909063) (lf 138549069316126) (lf 15503909063) (lf 15503909063)) (node (lf 123709958095064) (lf 1130537656284774412) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7453250302387237781643) (lf 3522869) (lf 7231799298206673846292) (lf 7453250302387237781643)) (node (lf 1974447) (lf 963882476215304259) (lf 1974447) (lf 1974447)) (node (lf 100344827939107644646129676) (lf 116559910174766) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 138001057972280) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 3490145) (lf 8707745990788493377558) (lf 99516339626131)) (node (lf 135801968320663) (lf 900814488306286608) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 139650191573046) (lf 134704738771141) (lf 134704738771141)) (node (lf 13503521126143666995246) (lf 5239505895649074839560) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10537312397) (lf 734173611149213724) (lf 8781695105466144456742) (lf 10537312397)) (node (lf 1564735) (lf 8264952078723155656732) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 139652339056726) (lf 778323) (lf 778323)) (node (lf 69826975162455) (lf 8781532959386884407304) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 8560172032700990390284) (lf 9463472261)) (node (lf 3154468875) (lf 1144009971319988270) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 7527136367765052981292) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3178821) (lf 828743700665794580) (lf 918828891447050372)) (node (lf 12282388627) (lf 1080980466318344259) (lf 12282388627) (lf 12282388627)) (node (lf 16040845511) (lf 7527136372163099492404) (lf 16040845511) (lf 16040845511)) (node (lf 16175145189) (lf 1130522266879852612) (lf 16175145189) (lf 16175145189))) (node (node (lf 3691241495) (lf 3309935) (lf 9076870023447705403414) (lf 3691241495)) (node (lf 105565532897460) (lf 963870381587218448) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426780905495) (lf 9371909865326282195008) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 639585919246123016) (lf 1974385) (lf 1974385))) (node (node (lf 14966841503) (lf 963856087936163868) (lf 1062950674377605176) (lf 14966841503)) (node (lf 17114325175) (lf 8855337961075482624028) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 698139315229851656) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 8707836055084459556872) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3473693) (lf 9076842996352382992396) (lf 1543626759)) (node (lf 11611234445) (lf 918839882200670272) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 117659287601196) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3539273) (lf 1107966880113098772) (lf 10671480967)) (node (lf 99517816152213) (lf 16107462768) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 8855446060660679245876) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930605) (lf 127553751547984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870385950048390) (lf 3219847) (lf 9002839860469435924516) (lf 963870385950048390)) (node (lf 1564843) (lf 14227767312) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 9298239987019668127816) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 7231799291609604079624) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1368227) (lf 864777994370547742) (lf 8560262135479863541828) (lf 1368227)) (node (lf 1630403) (lf 9298167905236374257692) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 85221278613512) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527037) (lf 8559928838321111941132) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548875) (lf 8523751489) (lf 8559964867118130970636) (lf 548875)) (node (lf 10847144907794593103878) (lf 963864884029186092) (lf 9076843028238220197958) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 109961766567966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321375) (lf 882782497342185484) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205138888510980100) (lf 3326247) (lf 9002749776382260445198) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 963880277192015939) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921869) (lf 7896071250339426730030) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3539287) (lf 8560036930209727168534) (lf 14161207443)) (node (lf 65424633159703) (lf 954848888546885648) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 7896161326730020814902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253979) (lf 109964249595920) (lf 9076843009546522525732) (lf 253979)) (node (lf 8389107741) (lf 9371720694350722990108) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509781) (lf 9371954912317672259668) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 7231952413996934955016) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7969741114352389636108) (lf 7158066364012550996100)) (node (lf 1908901) (lf 900827139535339566) (lf 9076861052532334362712) (lf 1908901)) (node (lf 1646665) (lf 95669054717996) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 137998239399950) (lf 827459) (lf 827459))) (node (node (lf 24740957921293) (lf 3391803) (lf 6125057704176870785044) (lf 24740957921293)) (node (lf 16174817453) (lf 1080976071694614604) (lf 16174817453) (lf 16174817453)) (node (lf 130306960629957) (lf 117659421818926) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870068535266164902) (lf 1130533261190987832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670533) (lf 3342691) (lf 8707754997987748134934) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1144008871808172048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 7822338327135587500096) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735783) (lf 6124949611188743929864) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832345229) (lf 878296495806578716) (lf 882806687403638840) (lf 14832345229)) (node (lf 8523358271) (lf 8855256896282189807644) (lf 8523358271) (lf 8523358271)) (node (lf 1007699) (lf 9372026976508780085344) (lf 1007699) (lf 1007699)) (node (lf 13798700558169410289718) (lf 7969885227341442498568) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 9076689873965052117004) (lf 10000375941)) (node (lf 15772000427) (lf 1008905283517022260) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 105564659515436) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3293509) (lf 7305793440084505690132) (lf 1171471)) (node (lf 1482805) (lf 1080981565829988419) (lf 1482805) (lf 1482805)) (node (lf 130856783528134) (lf 9371810779537410097204) (lf 130856783528134) (lf 130856783528134)) (node (lf 1925227) (lf 1130533261996294212) (lf 1925227) (lf 1925227))) (node (node (lf 30238650327059) (lf 3195253) (lf 7305658340891777351716) (lf 30238650327059)) (node (lf 1007677) (lf 12885426192) (lf 1007677) (lf 1007677)) (node (lf 103367511405016791359471638) (lf 9298239982621621616704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584211049) (lf 5534689829625983565832) (lf 7584211049) (lf 7584211049))) (node (node (lf 15101075615) (lf 1080953531236483100) (lf 9076861034940148318264) (lf 15101075615)) (node (lf 9371810785588483047582) (lf 8265060165114212745244) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224371956932425629850) (lf 738675560167014408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 8781695088973470040072) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 666610815545278478) (lf 4764917767)) (node (lf 15906218149) (lf 1008911876090257472) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906121) (lf 9298167914032467279916) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 1130537656955863062) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 3391821) (lf 8781695095570539806740) (lf 9346855575561)) (node (lf 101716973625493) (lf 1135039055815114819) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 131953475846196) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 110016382146554406048989228) (lf 138004682096720) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825393685) (lf 3441021) (lf 7969876235535350530084) (lf 3825393685)) (node (lf 1466523) (lf 1135030259721961488) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571270) (lf 9372081006510169096264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 8707538817509052563464) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078338053) (lf 1008893184392585246) (lf 8707908145663846449220) (lf 29140078338053)) (node (lf 46734412161093) (lf 139648446742556) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1130522262853320712) (lf 14832804045) (lf 14832804045)) (node (lf 1139548160517701820) (lf 6124985642184786214924) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 8389402689) (lf 6789140486433576091660) (lf 1204357)) (node (lf 15503646887) (lf 1080958479508570156) (lf 1098997064119550032) (lf 15503646887)) (node (lf 47833655336967) (lf 116558836432926) (lf 47833655336967) (lf 47833655336967)) (node (lf 2089183) (lf 1130512367516958732) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3506477) (lf 882783597659455502) (lf 1006739467)) (node (lf 16040452239) (lf 13423370312) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 109962840309806) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946329107) (lf 3440987) (lf 828744800177422358) (lf 1946329107)) (node (lf 105015777091751) (lf 1134992876326060048) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 117659958689846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007368015970476) (lf 1130537662727225452) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269907) (lf 123156241842192) (lf 8560118003799113007142) (lf 1269907)) (node (lf 16980123837) (lf 7895990175650529263644) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627905638600) (lf 8855446079352376918102) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980628) (lf 8560117987306438590472) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 828739302619283468) (lf 2483101701)) (node (lf 1908921) (lf 1008901980485607470) (lf 9076870068527682142312) (lf 1908921)) (node (lf 40136939708425) (lf 7822230229749414133804) (lf 40136939708425) (lf 40136939708425)) (node (lf 942187) (lf 1130493676355878932) (lf 942187) (lf 942187))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 738671708118220820) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 13690830915) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 9298167915131978907694) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282160193960349040712) (lf 891820483057057819) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954848892909928580) (lf 3260777) (lf 1062931982679932950) (lf 954848892909928580)) (node (lf 35737953558581) (lf 11677319184) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 7896161332227578953792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194287) (lf 630578719991365640) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551816850382935736334) (lf 810733699330375708) (lf 9076680890955053170744) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 7822284264148849655836) (lf 4228243487) (lf 4228243487)) (node (lf 1810635) (lf 138554572243056) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 9076689871766028861448) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221666949) (lf 3358995) (lf 1071933684510752780) (lf 13221666949)) (node (lf 1417261) (lf 12080144436) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 7822338316140471222316) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 1130494776001740822) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3227975) (lf 891794095449096212) (lf 25840603766799)) (node (lf 31339638464533) (lf 1080987066810892384) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783495310) (lf 8265060178308352278580) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906726059) (lf 972886377069330459) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145171) (lf 3342709) (lf 8707610890496253411364) (lf 118209782145171)) (node (lf 417835) (lf 963880277192015888) (lf 417835) (lf 417835)) (node (lf 135804250415315) (lf 8855392028460266979400) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129722695761) (lf 7231790284410349322248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 123158188507292) (lf 1134996726765027356) (lf 8707755023276515573828) (lf 123158188507292)) (node (lf 1581247) (lf 7896161312436369653788) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 828747552714588168) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 9003074032256896827400) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 7231799294908138962958) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 12885450816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 9372026947921477763116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 828752501791981604) (lf 15638241445) (lf 15638241445))) (node (node (lf 1224988445433233416) (lf 3178833) (lf 6125057705276382412822) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 16912769148) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 9372080995515052818484) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639757) (lf 1044953867785797659) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155863) (lf 3383707) (lf 8560181053094384680996) (lf 5973155863)) (node (lf 2056347) (lf 16912449552) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061472918) (lf 9371909871923351961676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 6789140484234552836104) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773348927598900822020) (lf 10603749406) (lf 9076861041537218084932) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 7895990176750040891422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832738461) (lf 1130533257969762312) (lf 14832738461) (lf 14832738461)) (node (lf 8523800639) (lf 666609716033650700) (lf 8523800639) (lf 8523800639))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 7969732107153134878732) (lf 1204359)) (node (lf 1515687) (lf 11543273516) (lf 1099005860212703312) (lf 1515687)) (node (lf 12027736550504384708614) (lf 123155906297886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510288977) (lf 972854493581082636) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3457327) (lf 1107963581578215438) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1144024264971190339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 9298077843139431333934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704491029) (lf 3375457) (lf 9076626829067826954262) (lf 5704491029)) (node (lf 135801968418983) (lf 1008893184392282128) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530389) (lf 9298167919530025418806) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856929839) (lf 1130538762238869612) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10478164980977407000588) (lf 548880) (lf 1044926379995037734) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 9371729701549977747484) (lf 12684992669) (lf 12684992669)) (node (lf 123159866671304) (lf 131955757547606) (lf 123159866671304) (lf 123159866671304)) (node (lf 9298262528114529304756) (lf 882780299124572168) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 9076626823570268815372) (lf 4630618117)) (node (lf 1400875) (lf 11677491246) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 98967589650476) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3473729) (lf 6789149498030877360148) (lf 112710479093893)) (node (lf 7717969971) (lf 1144026463994478659) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097415308) (lf 139649654702126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132506789404873) (lf 107762542051396) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087519248516) (lf 3244397) (lf 8707908120375079010326) (lf 954862087519248516)) (node (lf 106115288719541) (lf 954862082686615568) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 8265105220901695832128) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773452463) (lf 9076428662987640897544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546511) (lf 900827138327379996) (lf 8781541992974418231352) (lf 10671546511)) (node (lf 12953575583) (lf 9298023790048298139676) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 698134917183275016) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 1071931485487497224) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 8707836057283482812428) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 12215148598) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9298077842039919706156) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911371) (lf 3408201) (lf 9076689878363098628116) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 15033172035) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 116560312827956) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941613) (lf 1062958374113345606) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145159) (lf 3309943) (lf 828752496758816804) (lf 118209782145159)) (node (lf 1548459) (lf 13690830864) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 123158724870216) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 8707529810309797806088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 1144000075715338268) (lf 1044942872669454404) (lf 303139)) (node (lf 581699) (lf 9298113862040845713436) (lf 581699) (lf 581699)) (node (lf 6241820701) (lf 1130511267736879112) (lf 6241820701) (lf 6241820701)) (node (lf 8389566573) (lf 5534662810227242549260) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 6125057700878335901710) (lf 13355835527)) (node (lf 34637770711055) (lf 1135014321366990912) (lf 34637770711055) (lf 34637770711055)) (node (lf 12175328511995280900106) (lf 8264952088618760306734) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443547845) (lf 1130512369127571492) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250834952) (lf 3424597) (lf 738672807629848598) (lf 1225023080250834952)) (node (lf 9002839869819446395028) (lf 17046683715) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 9298023804341949300790) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823949) (lf 1130533263338471512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5973155849) (lf 107212852920336) (lf 1062939679261327396) (lf 5973155849)) (node (lf 4362575917) (lf 86871887822876) (lf 4362575917) (lf 4362575917)) (node (lf 48934106603593) (lf 131955086458956) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101522781798452) (lf 8707601867903835865096) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12148056197) (lf 783720904101576748) (lf 1098987168514834502) (lf 12148056197)) (node (lf 112713432342661) (lf 7896017198347805163550) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523620447) (lf 1130537656016338952) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 9076464693983683182604) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 548869) (lf 8523849825) (lf 7305586270103599759372) (lf 548869)) (node (lf 56628540203047) (lf 918828892922937388) (lf 9076770970644182138950) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 7896071241543333707806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321431) (lf 828739301008433164) (lf 15101321431) (lf 15101321431))) (node (node (lf 1140924423) (lf 3227943) (lf 7969732108252646506510) (lf 1140924423)) (node (lf 11142328842320922066958) (lf 918844288233209928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1663115) (lf 9371765740242601426990) (lf 1663115) (lf 1663115)) (node (lf 7986815079) (lf 1062939682415673380) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3424599) (lf 9076536757075279380502) (lf 12013707411)) (node (lf 31339772698647) (lf 810733698323546128) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 112162400469046) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 1130533264412213352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056277933621256) (lf 100060054863888) (lf 8707836070477622345764) (lf 1261056277933621256)) (node (lf 8389107765) (lf 8855211860285916020764) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 9371909876321398472788) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 8560036922513145774088) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597579) (lf 3318163) (lf 9076536751577721241612) (lf 1597579)) (node (lf 15637733513) (lf 1144008871808360492) (lf 1108016358136594512) (lf 15637733513)) (node (lf 14430036103) (lf 139648580960286) (lf 14430036103) (lf 14430036103)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3359031) (lf 675621313334919188) (lf 1155085)) (node (lf 16174817455) (lf 1008918477656555596) (lf 16174817455) (lf 16174817455)) (node (lf 100344827939109294114897932) (lf 9298113871936450363438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 1130522266074546232) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 3514795) (lf 9076680872263355498518) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 1080958476085461008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 7527172407557188288576) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503584176538450182190) (lf 5460866824533992112136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12684861589) (lf 711654507528044572) (lf 9076843010646034153510) (lf 12684861589)) (node (lf 4362592311) (lf 98966515908636) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 9372081014206750490710) (lf 778315) (lf 778315)) (node (lf 69826975031351) (lf 9002893888271801679880) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 891789697402585100) (lf 10000343173)) (node (lf 7181033515) (lf 900818892459933748) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453707914) (lf 3195205) (lf 8560117993903508357140) (lf 918828892453707914)) (node (lf 16308953267) (lf 14227767363) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 7822284277342989189172) (lf 14966907023) (lf 14966907023)) (node (lf 15638241481) (lf 1044942876092203076) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838725143) (lf 3457393) (lf 9076897045045469675542) (lf 5838725143)) (node (lf 516157) (lf 12214255632) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151174) (lf 123158187999296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946281) (lf 8559928836122088685576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140077751713934) (lf 1008895937198424092) (lf 1098979471933440056) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 109961632350236) (lf 12819226783) (lf 12819226783)) (node (lf 1728667) (lf 1130484879457419272) (lf 1728667) (lf 1728667)) (node (lf 1144050110474928310) (lf 8781623031379431981064) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 9076861010750892507148) (lf 2617368583)) (node (lf 15906218155) (lf 954868679756505152) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906181) (lf 9371909854331165917228) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 1062934734277804054) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 3162443) (lf 8560262109091584475156) (lf 11745222791)) (node (lf 134702322573477) (lf 16107044931) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843385361) (lf 123157382692916) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722466349) (lf 138004279394384) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851398) (lf 3375485) (lf 9076626836764408348708) (lf 963870386419851398)) (node (lf 1564827) (lf 1135023662652096528) (lf 1564827) (lf 1564827)) (node (lf 135804116164759) (lf 9372026963314640552008) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 7305586267904576503816) (lf 1990771) (lf 1990771))) (node (node (lf 1400995) (lf 900809546275553310) (lf 8707836088069808390212) (lf 1400995)) (node (lf 1663171) (lf 131951865233436) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 137997836746760) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 9076437672385918910476) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523620417) (lf 8707538819708075819020) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1008900885470511148) (lf 9076861042636729712710) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 7896125284738862252062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827031) (lf 882790748511567884) (lf 1827031) (lf 1827031))) (node (node (lf 13490004103) (lf 3375405) (lf 9076536752677232869390) (lf 13490004103)) (node (lf 16040452267) (lf 1080973869248479299) (lf 16040452267) (lf 16040452267)) (node (lf 59928551710789) (lf 105564793733166) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927751) (lf 137999850012710) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161436819) (lf 3277145) (lf 9076545764274534137878) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 1008892084880637968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 8855392018564662329398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368016167116) (lf 1071986464089030764) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 221203) (lf 112155286855696) (lf 9076861023945032040484) (lf 221203)) (node (lf 12953559221) (lf 6641611578635998052380) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764553) (lf 131955623329876) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461493) (lf 7305739390291907379208) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8560036924712169029644) (lf 1089541)) (node (lf 15637880997) (lf 963865983540813870) (lf 8781713156148537688168) (lf 15637880997)) (node (lf 44535120453701) (lf 9297942734051098345516) (lf 44535120453701) (lf 44535120453701)) (node (lf 827427) (lf 1130522263255973902) (lf 827427) (lf 827427))) (node (node (lf 42333143965709) (lf 3473723) (lf 6789140490831622602772) (lf 42333143965709)) (node (lf 1974465) (lf 1080976068271767619) (lf 1974465) (lf 1974465)) (node (lf 121509793800333) (lf 9371909855430677545006) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 1130534360702631992) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 3178857) (lf 9002902903167637831702) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 864786790262095888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 8855355995265201438784) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194343) (lf 6789032397843495747592) (lf 16175194343) (lf 16175194343))) (node (node (lf 121506572181645) (lf 783715955829489692) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 4228309039) (lf 100066027552796) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 138553498501216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213249465437307715638) (lf 8560181037701221892104) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 972854491232206860) (lf 11074117765)) (node (lf 11745452171) (lf 1008905279020490804) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 9298023798844391161900) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 1130538756333289492) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226315) (lf 3342661) (lf 882786896194338836) (lf 25839664226315)) (node (lf 31339638579237) (lf 14362001475) (lf 31339638579237) (lf 31339638579237)) (node (lf 122059348295822) (lf 7822320306140008218676) (lf 122059348295822) (lf 122059348295822)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3228021) (lf 747687703466000420) (lf 47832447049751)) (node (lf 516147) (lf 1135012667535654928) (lf 516147) (lf 516147)) (node (lf 103367511432038939215052822) (lf 138551351017536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913489) (lf 6051198663690790535176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15101075613) (lf 1080949679992627228) (lf 891820483728162884) (lf 15101075613)) (node (lf 1581121) (lf 112160655638556) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1130493675550572552) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 9003056017858387312648) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 8559955861018387841038) (lf 4765048839)) (node (lf 12684992653) (lf 1080969474624847936) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874296258756) (lf 9371954890327439704108) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3440973) (lf 9076843000750429503508) (lf 44531361898509)) (node (lf 134702591025301) (lf 1135039060579942512) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716465226405969936) (lf 9298239976024551850036) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104396091627) (lf 138005084799056) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5972877333) (lf 3506557) (lf 8560172045895129923620) (lf 5972877333)) (node (lf 2056371) (lf 16107044880) (lf 2056371) (lf 2056371)) (node (lf 8191327264458147414166) (lf 8265096220299510841420) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 8781325793804024987656) (lf 16443662515) (lf 16443662515))) (node (node (lf 55528894341157) (lf 1080953531370700830) (lf 8781695121958818873412) (lf 55528894341157)) (node (lf 55531042086981) (lf 94568603549726) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353237) (lf 1044920334828765192) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 6789068428839538032652) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 7584096321) (lf 7231862344203410636812) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1080958476085649452) (lf 1108004263508508752) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 117658348077086) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1826975) (lf 85221547048972) (lf 1826975) (lf 1826975))) (node (node (lf 5033287691) (lf 3522861) (lf 8560172033800502018062) (lf 5033287691)) (node (lf 96218744414351) (lf 1135017065582231619) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 9298059828740921819182) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704425491) (lf 3490139) (lf 7969822184643240591382) (lf 5704425491)) (node (lf 135802505339063) (lf 1144000075715018768) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400518164) (lf 9371909859828724056118) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298226494919463764140) (lf 1108015258624950299) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269899) (lf 123151745310736) (lf 882796791798988838) (lf 1269899)) (node (lf 12685058221) (lf 8264925057125391384604) (lf 12685058221) (lf 12685058221)) (node (lf 123159866687700) (lf 123159664394326) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513980596) (lf 8707691939896383438856) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 8560117989505461846028) (lf 4630585349)) (node (lf 1908873) (lf 1080959579020197934) (lf 9076897090125446414440) (lf 1908873)) (node (lf 48933703852103) (lf 7896017206044386557996) (lf 48933703852103) (lf 48933703852103)) (node (lf 876611) (lf 1130494775867523092) (lf 876611) (lf 876611))) (node (node (lf 95118293049483) (lf 3375425) (lf 7969732111551181389844) (lf 95118293049483)) (node (lf 3557187603) (lf 13691805772) (lf 3557187603) (lf 3557187603)) (node (lf 1062962225558880396) (lf 9371954891426951331886) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1621353597059760200) (lf 891820488761327684) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 954862087519248530) (lf 3309929) (lf 1098960780235767830) (lf 954862087519248530)) (node (lf 3825655861) (lf 1135002771930857488) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 8265096213702441074752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114718443) (lf 8559919828922833928200) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960965571011592206) (lf 819740898585133084) (lf 891813886658396216) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 7896071240443822080028) (lf 8523341871) (lf 8523341871)) (node (lf 2056413) (lf 139654083887216) (lf 2056413) (lf 2056413)) (node (lf 140204310323415) (lf 972852292208951304) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 1098955282677628940) (lf 13221798021)) (node (lf 33538124849165) (lf 864791188510081078) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 7896125292435443646508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 828744798566572054) (lf 1990819) (lf 1990819))) (node (node (lf 9961376916589078724614) (lf 3293511) (lf 7969885233938512265236) (lf 9961376916589078724614)) (node (lf 64325255864357) (lf 1080987063388209219) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 8855355988668131672116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943819) (lf 1130522267014070342) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 3228023) (lf 9002758795676143108132) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 13422362640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441748119) (lf 116561655005256) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584194641) (lf 7305577260705321746440) (lf 7584194641) (lf 7584194641))) (node (node (lf 123158188507292) (lf 1134992876326379548) (lf 9002902928456405270596) (lf 123158188507292)) (node (lf 1581245) (lf 8265096193911231774748) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 1130504670667014152) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 9076861008551869251592) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 7305586271203111387150) (lf 13355786375)) (node (lf 1433647) (lf 13087801408) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258696) (lf 138550008840236) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443613413) (lf 1130504672546062372) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389073414974177288) (lf 3244369) (lf 6789140491931134230550) (lf 10035389073414974177288)) (node (lf 6936804533563976614036) (lf 16912449603) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 7527136373262611120182) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 1130531064315183192) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825377289) (lf 3506559) (lf 8707755005684329529380) (lf 3825377289)) (node (lf 9224227824150015983770) (lf 17046683664) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798001593970114710) (lf 8855446073854818779212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 7231862342004387381256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414894044026257412) (lf 1134996726899245086) (lf 972886377069412422) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 95668115193886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353181) (lf 1071941932593037320) (lf 16980353181) (lf 16980353181)) (node (lf 115457101795695841518534718) (lf 7969660049559096819724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 8560027917512914272268) (lf 1335431)) (node (lf 1368201) (lf 13087637548) (lf 1108013059601662032) (lf 1368201)) (node (lf 14430052551) (lf 9298167906335885885470) (lf 14430052551) (lf 14430052551)) (node (lf 12986944728738600517712) (lf 1062934733606715404) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3506479) (lf 8707908115977032499214) (lf 11476787339)) (node (lf 1433773) (lf 1144024269602144328) (lf 1433773) (lf 1433773)) (node (lf 100344237589254090412032012) (lf 9371864819434403758126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 1130511270958104632) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425477) (lf 3408225) (lf 7305793441184017317910) (lf 5704425477)) (node (lf 135801968418967) (lf 10603446288) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 9371954895824997842998) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574767) (lf 1130537662861443182) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020038606868) (lf 138546786885648) (lf 1062940778772955174) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 7084360458003596869660) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 9298239994716249522262) (lf 778333) (lf 778333)) (node (lf 1135041811574325428) (lf 7969876220142187741192) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 7305793435686459179020) (lf 2483200005)) (node (lf 3154485291) (lf 1135002774548742190) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 9297969755648862617644) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 972858891627593748) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3506497) (lf 8560036929110215540756) (lf 112711552966797)) (node (lf 12282405043) (lf 963886874261880899) (lf 12282405043) (lf 12282405043)) (node (lf 16040681671) (lf 9372080992216517935150) (lf 16040681671) (lf 16040681671)) (node (lf 16175145191) (lf 138001863278660) (lf 16175145191) (lf 16175145191))) (node (node (lf 1237015) (lf 3162479) (lf 9003056025554968707094) (lf 1237015)) (node (lf 12416639157) (lf 12080021520) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 8855401031261475225664) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040911023) (lf 5460875831733246869512) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819095703) (lf 918823944650850332) (lf 9076689898154307928120) (lf 12819095703)) (node (lf 17114341567) (lf 9371810766343270563868) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 1130480481410842632) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365782) (lf 1098953083654373384) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 8781623033578455236620) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 12214362166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 9371864818334892130348) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 1130512368188047382) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 3424585) (lf 1044916484390387732) (lf 10671480971)) (node (lf 101716973740197) (lf 15033983072) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 9298113875234985246772) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478765) (lf 1130533262130511942) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 819742003734659206) (lf 3342711) (lf 7969822192339821985828) (lf 819742003734659206)) (node (lf 1548443) (lf 1135019264605519888) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 9298167929425630068808) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194349) (lf 6051207670890045292552) (lf 16175194349) (lf 16175194349))) (node (node (lf 319523) (lf 774708756708950046) (lf 1062957271447371844) (lf 319523)) (node (lf 614467) (lf 117658213859356) (lf 614467) (lf 614467)) (node (lf 8389369933) (lf 891787497707888648) (lf 8389369933) (lf 8389369933)) (node (lf 8389566525) (lf 6051171644292049518604) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 6789140487533087719438) (lf 11208417415)) (node (lf 61027123585063) (lf 1144019869408149568) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679563) (lf 98967723868206) (lf 1679563) (lf 1679563)) (node (lf 16443547813) (lf 90170356006948) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3473749) (lf 7969732112650693017622) (lf 1204243)) (node (lf 9002857884217955877012) (lf 17047249022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9371810780636921724982) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823917) (lf 1130534362850115672) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261038683465875464) (lf 86865915133968) (lf 1071946878650286116) (lf 1261038683465875464)) (node (lf 4362575901) (lf 6420241642551826022428) (lf 4362575901) (lf 4362575901)) (node (lf 5973401685) (lf 138552156323916) (lf 5973401685) (lf 5973401685)) (node (lf 13724936101522781667380) (lf 9076536749378697986056) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15369412773) (lf 810742501865848876) (lf 1107994367903793222) (lf 15369412773)) (node (lf 117111478853765) (lf 98966650126366) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 1107970729612066824) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443547838) (lf 6051207673089068548108) (lf 1148555360443547838) (lf 1148555360443547838)))))))
set_option maxRecDepth 524288 in
private def p38572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d446c9322a76b05f48ae53b3834a013497853b187ba1a4c29d841aa337466c8a790fd22ba0c1c180875327034e0444653af8022008433e93ad8a4a10329d5c1a52753004400e852702694e9e137826506ed4e96067800ea74749ec46953a1889a00dc1ed9355126205c40bb896521fa42d446381a507ea1414978539f8a520bbc09c539d9236222a9cdd33d11894e663278742a72f09c425880c4a72b197435b455b8ab6155c2e653938d6e4e46990938fa60624ba9c6d17902fa4c1e11a915c8a0f0f6c334850707e915d61f2845f260d15ce2b985bb0ae94e2e27b8570a7131dac33e8658a70f14241fa53858cfa1494984525787c6495a9c1c30d06014e0645a89390d654dfe216845b0d6e19848b5537d87b207429bdc0350062406a9bcc6930a8a106a9bbc1c126914dd648d883a865f1a9c03b842a865b0cb41b1832ea6e701143e352f783ba4bda9b8c79505861c62180c1df06014dbe0ef8309041e4c3c35c536d910e4dae4ac8846a6d3195432493678abe10aa9b2c0150022057a9b1c01102c10c06345806b041d0bf6180835b05f94d86307841f0ad94d7e30a87310ff54a161e49284a6bb4d6c665838b18614d6e1c0837b06fa30fa0b3c5b70b620f143ff416382ce00740b1535988fe133a3cfc10502651e663bd8bda8e331e7c32087988e2b1c6431f871491272524449535789aa1334050c0a101d5225e4618896a6ab1a2435b535391a24c8a9a8c23f05114d3e34082028a3f147c2e6534d8da21d0a9a5c0990181085e1e183c7042d4d260828160a68f18f431f8742a68b214c25088c311e54d0e0588bcca68322d449c533f8cf249c299ec96311a24c828cdc6890d16466a0f9c1dd007609640f9533b8da21c5a99cc09901d51f1e04c80c48f871f0c32487c6a66f079499ac6a9042d4cce1f185e50bce103a459c357118622ca454c96111514cc618d856ea65f0264061532d832e0644061532b89f21dda4a6c96512994ca617081328497079c125802ca61b018c98653278612083a992c01f0cb14c8e34b932187ba106298fc3dd00de106a4a8c94312a14c7615f8376a637015409a531983ca1a9432c5317925220d298ac10d0aae140a989c609099d21e604688792623259441b530f925224ba47ad30311e94c361ee8419011a23444b1883492db25b447ec96111f94c2e07584cea6130f8c234930780961032982c6590fae1dc42e643f387b60fca20bc3dd082d4c0e4b188d0a60307740f952ff80e6024a97cc7d725f14bf61ed8661088a0fca97dc26706ed4be63b685cca5ef0b54331803f03e94bd633084490d6d4bce3c887eaa5e3041409a40cb8c320f2c40040c7818e004c06552ef89c203e2976c5ed07f212d2975c7d50c221eec3ff52e9831a0ec40a281b8a5cf1e343c386588fdb1f541df860b0ffe1a841ca85e90fda1b4409b44a78c164b92250c4a10b46129a972c7d5077e2002971c603031a051c0db92e18a964b7e416886ea5bb36a44028db0a5b730844028c1aa5b317cc3f6413d890a1f6430a873710020d9436d41378fa61fac3f6876b0cee1962005c137002a04f2002c00b000a125c05a52d780aa1022410c00f1042207a42dc96110b54b561e48802a5a719cc20352d18cc607ca967c3c50ff94b362ae842aa5971a143a686b8a5931eb431586b6a58f06f495c816702c20f04146810b021a0ddc26084c707ae173494ec1d90bd60742004c00900024a72962c2c706ed4b0e2f684b8a5830afc19452b9837a4ae407552bf80aa04e295ec055257714c409c52b98046058295bc963125d4a6e0c8929aa56b49045e780b117114ace082816490071f5440152b187c6078c02b802ca55f13dc2e652ad8cf212b420752ab8bda17324a9c92f127f258c49f4827904e254a954d2a112614a9e3fd87f31ad54a96340805708154a8e0de815f004603aa950c96510f14a7e3b587c49103014c17a8138905720ac44040a5832e029294ec6610d6e49cc1fa4b87815e02c45c3529b8b9a0d840d852998bce4a2e23f84b498e7202c4038c7290d74a2c43552978faa200294ac7d5042e1a943548802a5271d04946529183ca085a947c10502bd4a3623f84d2a51725d448e4127825a049c01652898ee61f12943c5ed0a654a163ea86150e822002941c1e50d56085a420c959108124f64ac893c914b1dac3ca4833906622924bcc95912f14a062f4927f873649f63e987eca4f725944635279923a240e4ba89029217214448f489192d62242483c927121520b64168906a4ef233448d887e8ffb1f543fe52758d6e49ce4638965126132261d683b7191149c63688710a4df1a6c365526d8c7a1f024b7d24912dd251e35087c0905f20bc4a3526b83ce07a41bb52699106258c4625259874e4962933c82f109e03e2430c8b910a325ac430483190622142932c2dd117222864b588a0a4c70f9c1f485cca4c313d42a5525f8dca098292ec18b0bc6067a92dc5030b99496615a8310a4af19f4206525590ee24a64b18882918320cc460481d903a24a431d489d9292227244cc9751131494e082802ca4a313dc29a524f83fa08ea4b4c96b12d1493645b924b92ea21aa439c92710e525ce4ba8972a49320c44335247831602b40d0924581f2490e430896b109549069208c5b015e2ca2920c0ad01662d7291fc6db06e2173291ec4850999) (ReplayFast.packedGroup 6 0x3de4031816327f2235c48d893728964dec9de53f9a7f23de2a25c225283a4d548c0866122d614949dcc05127711066112868907ba0c0c20c93c8a87b0e6c1bb5437a89e45c2a0ad171043a4d4a400c801230645c49a98f7900c64de4a09c21d229d20068b893531ef2018c112868907ba505418d88010d424a7c8c0865f287a4d529fac293266920069a9941306361f0c30c83cb1d0220029ddc1df27ea0a049dd5415a2e24d4c7bc8063044a1a241ee86af21fa08748a7816b216a50dc23993e32302197c9aa892f12c6220c468941f0601106644688b508314e869d9937aa6a745747bc8063044a1a241ee86af04764e8429c841b11ae234448d8963126e257441a935321fa158403f918302ee4d5485a862b27e21eb49d9830326f650529d0c2250d5e08ec8ae8f7900c6508403f944b116a20f40bb90b5269206f4842937b009a4ecc29393f1274245aa9bdd01b26f65146076808c8833236420c533580fe07941929334a7730f8c112868926aa4e5432d93b922f9513e7bc8063289b20f445a944b91b20894964c6892641257e34581df041e223445a893912be4b22a24c6290d694af697a86b722d6197c8c082ef2579511e070802ca88b14f420d5443810210aa92dc5e70856007423f860924b551062938598a7974f2c7bc53c5a78a23eaa1fc689272150f6497896311a210629f1c76b0cfa4f8aa0ec65f26a92336112868708b645ac1ed842d283a233448d893726fd50ee3f98db6a8731f746da5437844a11041ee85990a0a149c9f8916b006e0fd49399354a86b1a1c9bf5341907a4d0435a5423a68220f296ac74125a90896a118224a80f0204a03451d8a3a1732a17c1792169503626385cca2f70f94040856b085508968bd823722ba08947bc942f281950ce298840ca81b3de48ae917b281a0892a18c055081a102c29684d4a85f02049e5542d879e074249dc9651275135623f85cc89a313442de84d4844b508c112484392c6210aa11c23522f525064ac8940a7cb4f9485a4225a2e208948bd942322f210fca165423a2f6508ca16c2371ef1508e8b8915d044a45ec21a916b277e508aa15c5250b314efe33993bea853508c8ae4955a64e1da44468781116a2552a13c1bd02c1509630a9262a84705dc85a53bf8a4e4efa455c97511560d5aa10d0fd27ef45749a9c1711ef108968bd822526a608d403b8f7901024fda9edc69d27b54d4e8bd93530449507e0a5841aa6a708d49a953d7a53a07649e8c6090c494f063b587bea6a708dc8ae91711ef24f448ae805b00224fdc03f8079229e42149e083dd02ee42d49eb80ed26a6406c4b193b3118a50729ebc69703be4f041ee808d27ae20dc41d918312ca246c2b088c7111650749e492f10b2e0c0c0e58162a83b4fc49e3541b87360bdaa0cc3072791505e0238092a82b4ef494753e78f5a4f9c44653b180de4ec29dbc06f276e4c9a112c2251ef208dc8bd540b87c610329f4c5c30b7a15b2983c045012508968bd822527d24c1a317c62f0c4e4ffe183820ea77312c4207538d87c601449ff5307a2e24e3498393b902e205dc87e90b5020a4fc49d9901b01da0884842914f037a502c0b0856123054fc6293852927e245aaa09c5610636058aa08c2ef05d714a43cd42e185d60b841bb53b1a7624e74993540f809a069497881d103b617940e08624a64f077c993540b80c20c24a0593c8a81b05c40be90fd280e45e2a05c88d116a23649fc47238fe61c8aa01c69503be0834a01820ea7734ee48b893e9a7d2501c9c65409834a0742a03c69d07ca11849b354058c96193401653f980c64c8a9dcc0892772460c0318221229e4de487e81df0d264fe480d80ed210a4c8c46b891b11164f241069403860609dc951537987ba0c349bc93c9273b4e7446b53f980c64d4c4b188c5271a0f749fc9306a7ff12c420553b9a7724ffc8b85401895e12ac2e653ffa60e4b349e853db8ce64f6a9fec60f0b994ee611a915d27a208848a7823522ba05c40bb90fd216a15849dc9349203606f40769084a7734f041ee806127f64f24181830727714fee4428965118e4fe60b8817721fa42d4082804d034a4f1c09a53b7a76e2232966c3e50d36118496653f7a79645729fac68f26414fce0d2804d01850a361468267013e094a9ebc0610612083c4418963106a4f5c04653f18cd246029f7c4a90b994fb63b7837686430c741908376a7d705dc85a81bd26914fa687e8171260d4f9e45a895ea7cb05ac87e52fb8e1e1c4c3f292fa904f209c46653e38a620bbc3cd4265809a069404d826501814f860ef8061264f1a5499353df8da21c4a9eec7630d954f6e22e86caa7b30f6c01b83f4a7af4f049e853d58a724f4e1818164a77f0f8c9df53b982ee43f485a8561256508968bd93b9260e08949e8c17d22f14f3e428886ca6234c4446353c3806e141a112c69d07ca1184215855f0aba43f48c1805f278620ec48d888b044a453c9e6c1df0d2a0c341074225a79a08948ae53cd8d3a0f94230842b0abe4f2a9dcd17b22e24e349dc917aa79705c487e53bf80aa4efa9e4c1df0d2e083a9e3c5050a4e0fd48b553b9a77208848a753c592d6247c30f53b980c64f049dc808ca78300bc01b803327814f0e046816b005e00dc9e0d0b522d6149c1f18673277f119c20653bd837a42129ddc8d7273a08329dcc83d276f)) (q (ReplayFast.packedGroup 6 0x45c206917902de42d40bd823322b905be08b816f21fa01cc1129171081a45e421e93290d123a0473f8047020a4dfc32f8661230245ac29883e302720bbc179915d27624af48c18963125e0c8c935841886470c8c0df815ea6ff05bc87e8105022e01cc1129171081a45e421e9329256f1a2495e92b726a9466e04a80da82df08948b8840d22f210f4994816f02ea23449bc90b522ba197c330918323024f8c8b5517d8cf24e32206c11704661032468c1df0d120f749aa892f12c6220c468941f041d1036994820522e2045c112915d26fe10b4219916b0096103485a816d25fe43f2206c11700960f8c46682250a4e103433c917d255a466a9bfc225119a45c43449392a6f7087c8a7486790ce0d5c49388b0a6cf0b3409c5329a29e087c08b48cd822e089432f866123024e148b5488d916a223220cc225087a1a2446686a108314af60ef83dd1106234410793d508354ab602392fea4b711fc25c4f798da248f24afc6a10da21962487c04125ea49cc9c348fba64e231e98786b690774e4435a481fa71e1ad22c5c47f0999045e7bc8225022e10b4226844108aa45ac8b8917907c6162c02d806100be453c87e86ab26cd162e7bc8225022e11348b583e308aa45e42209171085a3a0473f858b1076149c02a92d7081a190431e867d2302231c29c855d0abe460c87e8687103e1da43d6895b128622241809412918f496c2ca483b8b163de41128117089a45ac1f1845522f211048b8842d1076157c040821d0856453c34186a322fe231c44688b5127250ac8c0865f0e9a1aca463c3e3010210ac351917f03be1a0c107820d06060a049de816290774f947bc458b9ef2089408b844d22d60f8c22a9179088245c4216858b0a4e0154206863d27ee43f42af94428b1750a47bc43f592d623ea08bcf79276a453c0308225276a453c345932907ca4dfc95e8539022e45e47bc93b9216a4eb487e85650ad615a4040918312be0c0c94783f522d64ab449a89371286246c487883b07b206f4842937b2766069428281db0c36162a1fac22507b6198401b92f5126224dc4b2891b118e20ec0de83f5210a14149d053b5843a4dfa9c3c3db0cc24e1a994d2bd0a72045c8bc8f79044a1abc8b8847707ba1a24031841b11ae246c49b941d02f2460485a935525ea196c8b583e300aa50ca956c055044a3a0473f86b7272a196c32f917d230214c420792ad27dd4af608b91791ef208949bf93b52652460c34393f1020a4fe4040821d2566453c18181df00c2083c44688b512724af29fcc2252652460c08b91790d5e45c423b853b1ab14fc67bc8117285e45e2994d3b526fe3de47408e7f06364ee485a81052566058c00d801100b6020403c81bf22e24214a26937b034a4ca49e3d3a701814ee608b917902f23de29dad3ad21f9218643083d2a75b045c8bc81731ef14e961ee9444a6ff045c8bc93b51ef14b2e242870ea58f4be42e6810d0a054a9e04e84d28a3f14b428f48cd844a1adc9ca865f22fa46049c486d108334b2c8bf41179ef2089420c81170a7215742af918321fa017c0b8915d103e257ca09481f861a504a08bcf79119a045c0309412822f233420c8f79044a4f1c87e93ad2772460c34393f1216a00cc08b808c8b37077c140820c822f020473f8e81258e421411291830d0e4fc485a83e5043a453c08b842b0b361a8c31092a722fd045e0ef822508b64dfc8b58931125e0f6c330896512c6231c40f888307ea083408b93a4a7e3020411292b306060c648a781df041e223445a89390d6e4dfc9f88598a77310649e390fd010223347bc82250d4e0c6c94f821d256646048a790b50cbe1a2c01986b724e64fe29d6c419278e43f404083e5044a20f441d93b9116a246c8a789391116077c345820f0606059400a86b726fe196c32f866123024eb48b553f981024acc85a82250d4e45ec94f845b230245ac32f850b27d70f6c1fa53c7883208949dc914f0d164f1c8c19383111a22d449c86b726fe197c3309181285645aa9e3d3b9229e3de420c816b216a4f1c8b5845b28814f1e0b590b50d4e08943458e811cfe0f6c33080370d6e24c4497896512c6231c44193c70602165c181814b028a188c31087c30f8a305c3b880cb279712fc2e653b9843a23329a9c74d0d6923367bc915d119a016c02f805d21fa4fac84248cd844a45749dc91830d0e1064a1088cd0d561a8c8a7917f0e9a4dba466c41901024ee48c1935307ca3de4215817708b642d48b59349006e06f446693a121094ee67bc93b900c2017c02e914f21fa42141489334a773106435393531ef208940bb8171216a43f4040917b020a4d2422d8165037a45ac1818325210a0f6c3308037229e4dec0ef868b27f6083a9a9c41907ca3de4112883d26a622d402d806100be017449c914f21fa4214355829108564cd4a1a9182a6a710641f28225107a20ec45a891b1272222c9e5808126a6460c343932726fe453c355842aa6a70894353917b26fe1a14345917f27ea453a4aec1df041d20060ef868b27fd10667bc822522e20f74344806326a6106429c841b11ae234448d8963111624dc4ae883526aa18ac32f8661230245ac29293b926f642141ec8801216a05ac87e856100f208748c19403229d200617793e3068a460c18187ac851b1b541464419a2e23de4031880121fa50548a794370832) (q (ReplayFast.packedGroup 6 0x111485850f7a1ee4fc488090f522064eb49c280670e9e0a0410891051252197c49786b29273045c49c8237247d24e649c94198096505603b8092a71f4c849c786baa8270c1c96c5403813a030a9ffd159215e458480d915ea7f70b0408853f98d364f029fbc2c50221003e9b5800ea7e3440422290f8a74700f434492d32746106a9cdc68900d200f49cd92d2a6bf440487b90f9220e43d4330806711f5497e33088fa9273497c03b918326be45b42229184905320a449c46bb8d76189c35c53ef8cf2496a9f2c53124ad4f8e03b9182a7ab1f143df83c3279318640e353bd8c1618929ddc483014939ee73d8e7d0b994ee6880843921f5261e03393b9130e43dc1869166a773019c4c393ad860e0c24883498783be261c4ae882511154e3624b83f2a6f308dc9bc537ba10610bc8405379a5fe0114025802f002a01cc08b816506064dec9bc908921063f7c84092d3118a24a48bc821f20f94de69bd811700e64bfc0258045002a05840d9816506064de49c692d9276a185c9ac93aca76b03bc10f9012a75b01cc181937925b22d4c10f93a1a026125c8a5538da03203bc5ab537b822e01cc97f804b008a00540b081b302ca0c0c9bc802f0856466c991868326f642247ef908b21021d3c9699389a4e64ca29bdc07306064de49bd80ef203e404c811901700ce25743a7930f26514dee039830316ae4de6979936901de02549bc92d1a5a245d42229168a6f310ac8cd868325d6019c4ae936f910e4dac06b5369a03e111480b535f889e110c8b7534fa6521984020893124f64faa995c30325654ca633086b4a6471a8c2155315a2c210e48ad52fba11210e484152f3a112111484052eba2a611148a552d9a1fa4b5e9ce9178a5ab19bc36552d3892e4bf2968c439085e45ba941d28321f94b1e33c840aa5731ddc32c52a58b76170c26752a38eba1b2a93ac497007a198493a92fca52b03649b6820ca47f48fc8b9843923094a0e46c888d0419497e92f9173085e45b292fc443086e45a28bfc5b122fd49663049358a48f42e421c90b2a47f113c21b9174a3371aac21551838d3a10aa8bfc5b5099d39fe33b92fa92eb498c963496b87c650c24b2c68b26dd258e1c4924692c3013473f48fb8d1623ea4adc68f2775256603c92a2929301e495c494383ca4a52496c7d9247d24ae1c5925e924f10f4a0e462f80d618ba492c3e32711246e0379378923301bca0c491783ba4b4248ac7d325e51fb63f684a6833f062c0cf41b5831a06d20ddc18d03751f863e587e083ef07740fb41f183ba07c20fac1dd03e906860c581a08347062c0d1419b8316066a0cec18b03390fc61ed83f087ef0f6c1fb48c3866a49620dcc18d037106de0c681b68423077c108420983be082220dc3dd083508360ef820c8417077c10547f78f9a1fda20ec3dd083921d6461887490d3230c434485d91862172429c8c310a522c649388b091c7249c49248b5924e238a414c8b5105120f645a883c904b246c41248d79236235a478c94911e123864a488e0909f252442748df92c2237a451c961114522be4b588ae904725ac41148ed92d623b2473c97511cd040e4ba8102914f25d445349139286256a23ec95908f923de4ac88f6907f259441f48ad92c622b240dc963103518ee496863a922324ac31d45af923216ba474c9150b5d239e48885ae9163245c2d748af922616ba23ec8e908f922b6473847c86af22c41ab4855915e0d5a411c8ad06ad040e42a8102801f208c007481b9036003a412c825001d20a6414800ea2f702049b4517980de4f22197c3e5065d085e0f28216a2e3078c9a7516b8fae4caa0f9c66703e545761f49314a29f1f549af50fd80de4c8a85ac7d325b142161f192d6921f0f8c9694111832a04423bbc7d70eed094e0f382528ff71f543fd47ff8faa1ffa0d8c1910361080e0f1820288130f8c204440f87c6103a36dc7d90db51fae3e987ea8fd31f4c3f447e78fa61f9a215c3e508550b2e0f482ca8a070fa428141c78326071a3f7c7d30fdd102e1f1840a880f0f8c20348cd8c2a4b52441c6a722f50a360f3828c908f0f1497540cb8faa032a112c083250505be1f192a4822f045c8b8816f00de4ca2107c4f70ad9045e08b821f044a045c423845f22d6118c8bc842d229e1a2c466890f25ea42d4497810512c6220c112868b03be045c4668073083e43f40b0820f037a019c8424847908e4dec8ae4847a29e0f9408b88cd00e6466c197842b23061a8c8bf8847210a024c00a9426a33723342af9179044a453c345811700e6024c025804722d642d480dc449121d211e08b88cd00e6019c1409327110e25644238093002a01140b0901b0366466a9bfc76b0f91231e34581df118e083a95ec2e906ed43f608b845f22d6118c8bc842d083e08943458303022e23340398165020a243c85a48cd822e43f495e807526fe45740b690b5282e4dfc8ae90fd02ea45e408b842d08c623340369170a70f16d4269537f822e088c95ed2bd26f708cc08b52bda1fa453c03592bd085a457408b914f00d605bc03b816d282e42d295ec8cd22f243f40ba915ca303025406c4e7f834a04cc01180c0919b43f473f811702de10648c188cd044a504c740c687118e4e0a73fc225022e05bc20c91830d0e23348ae88fb26f5106623183e50aba0cba206c6d10e1d0c8e0d981d882df) (ReplayFast.packedGroup 6 0x4c54004850527650016111842d022e001488090f504de43ec87e9303125e10b45aa426fa20243d43458067046639447298091085a118c22f90ff26be43e4353931520364bd418190a3126249ec49c923f097e13147ff80ff81fe0fc42e6928904dd0fc63b887c484df06bc09a81330a5e17b417c826f018d03fe0118109020e17340d780c3018217b413793a700160be43fc937e800b08cc111808f012210b400283f101fe232c7428e8322ea454c8b0806921fa256c88292d911b2462c1818309111a05940b1918d041a008c085810d0d422112465c117124a45348a580690d124c84981892f119524968828067022e39c40b28303124a2572738c067022e008c0ca810b020a24944ae830302c6497c73e91692166198402086b7126206fc93d93a707e612240624925911624a446b892f21fa45a4465c759265103fe1f880050466088c0478091085a11a407f8e851d0645d48a99161230a01a49d890fd12b6441496c918d11b2462c18186a1111a05940b1820d0046042c086884584ee45fc30b93590b9a031436b82ab274e0f2c3a140ff885a045c07f914d00d21a24923932081ff441407f48418cba1d5435a40ff811e10b408b80ff060621040b240ff80ce03fa420c091085a045c0118195021604349cb88410606058c92f8e7d037e07049d380c1018a06b42558e7a9083019c463895d0cba222c8bb88d721f90fc600282330446023c048842d08c6117c1f8914922c2456403386610c6204140b287818606231a318d1610d164ffa1f8c11707e23a14741918502f642e40829349034a04cc1328165037e0afc1bb83d7281d0fc64208e711ce645448a5817b0cc242b4082934927660694099826502ca06fc28282cd057e0ddc9d382f3018e455c24483f1119649ec4a889310f0218c497a484180ce1a2c420916d0cc24c5418181650d6e008c0828931124a42dc93d804125f92106345806702f6210498a884525e92106420932b216138d62f384b2924b122424a80c504e2461a422c303125e05940b18929004606540858105021a083471a82812176185c25f85cd037e06b49e348418d1603fe4ae80d79252440a002c2330446023c2168117000a211480f8841124a035c8a6939b2295035e0ef80d701fe0f6c8b44925a032404c80b90fd0cc24c0c497935481ff0254033910501ae45a401e80fe908310b4422808f08d22104492501fa2b6452406b9014924b45cc8a880d7203921168ba915301ae407a420c8412032404c03493b10d1243f44ad92d9204e4c0c81183030d4224bc0b28927272a00a481290210da22492420c0ef211d035e033809501de43f496c88d506064dac0b181b301ad00161198223011e10b408b846308be45bc0028105269205940d9830326f22104077936f276921064209153203e019c04a803d01ae21149b5927b110e0fcc313895c908321049bd9012908348fc93d893116a90016002927522924584857868b203500161ed9151216e40748c281df00ce00e40778095247e2314464881b10820454002527582f642b47f590b90d1649d28b7d15922da05ec8588105269205940d9830322dd4dee0339314a6f34e8424b936f80ce407c98ac661118d45be8b7914b202e019c345895d01de02549b740ffa47e2314494881b12ba03fc9e9508f8eb2187484784f08447087c11152f382520442969c65f0d6d48fe01e92d2a11f23dc49986baa11707346944c938cd24faa111c23704452d0e4ae939d083524660a5841a8447246484493790446045c838907d1686420c119941320fd2d16293940a968701ac03b832f2646423c845874f12ca08cc83f4b1b8eb21ad248ccb4304464de4979823304464de408b8b1b262a0114049801b163601942688c9326f6185c0e39359099e0f1c1e580c3018a1b5c0d282ab0e8648fc34186a1264223644468b451232246c8b3537b9816052c97d81a5247e4b645a2cb45229148fe91f915aa5f7074415480c0992706cc0a380d525f6324a98ac0ef276a4064a099014a5f70a8c14f81d924b20312979c11721f6440487a925fa1fa491e9819103925e2d563ac86ba9687088c9bc8117046601dc991842b0d0624e4032832f065a4c1c049804b168603bc9da901f202e409c92f901496872d540a58b4296372d540a5814716862c6c4c3c6170786071a49cd10121ea440c03382810e9e08344438929128224bca2487248447045c111893920fa01d48cd822725f524e69bc822320e2045c49c898727c64dec9df906b047205b483f4987a5f642249798077065e4c8c3459385211e422c846830d0e9e197c9c083008447261c1138222a47f05b48594223930e01d48cd893926f2045c96893b90096088c91f8595248e102291fd31525a2149c91f4987846e261a9d4c3590661003e00780d8a6d3012c975c673081543de39a84d0968b05b48564987930e045c87b823316894416345869722e943de8a6843922a52d1608b898712724b449c2804b26f2024c5a2910521ed491e3109358a20b4c549dc92d1275648fa5a2d31527720c1c96880ef248e149c9d491050b2a072c5a28b18a48f4c5491fc16d248d441600e8527275204e40d382bf05f12d160a38b44a1ef407c21c9018930f045c9bc893904660cbc03b9183264610ac34190f7065a4c1c0499417005e012c975936901de02544c381012172)))) (q (q (ReplayFast.packedGroup 6 0x43c40bb82e5239a4ce410e901684cb000c80d8fd704ca428402e82f120ff0234257c0f124490bc613284af21410b9680d8fd702d64412132c04f16b2483c1f281e300fa0264016826521e2406c7eb8f1d1e3209ac3e3934b0bea20e408690fe84cb3c7478c826b034a09944b082f105ca43d41bb914307aa06fc0e844afa0363f5c02e81f1246648e441a8929043246a406cc2810979000e5ac920f03e248cc91c901b1fae3c7478c8001005e000c01a80370066463c8fa90f1244a41fc25790a1043246a414080d926da12f2263c17d239912be340809900fa4ac408484c1098e20e428f84aea0ff406c7eb80f120fe428287dc1a5020a0bb4099501784ee12f48d44b5996b2405a85bc527210941fe0d2826b26952d66912901b1fae018c91c81f1246614bc331918f045245348e6452f8d0a14ba4b5c05527c922ce80d8fd708a2111c83f922c90731304a064569834a4d2a295c8f7107109fe80d90fb1fad08be80d8fd7006a08bc8c7427b85ae458a0f8c235239a07c480d8fd704f6483c912844708a247d491693bf280e42da13dd01b1fae10fc21a914883e307c491242578cda0fca0f8d239044246a43488235239a08b48c7901b1fae452c833803122a23c5c78e8f191e3603cc8ab910322aa02340b890a1241e20dc41a914300fa49ec95089292306457c106895d0ad2159426091f504f609fc18285cd0ce6173c4b590f105aa07c40fa82570cd622cc91d89710a561f8448785f316b145960bb91cca2c719ac0fa5157885a406c7eb914b20ce00c48a8923901e6023441b927b22be455c8fa515f8cda4e328abc45d241e1a3e3479155806203cc986515389021b6a195c2bf0655454680d8fd700c208848d4514ba0363f5c9128235239a452c91c82212352406c7eb822d231e00d411a91cd244a440c850914d8132406c7eb817102ee450c87881bd009a069497d514b888e11448a4c17723ea48b49df90f0a20b06f48a151038d2201840788281011a4c5c106510182fa48b287fc16b228543ee2239224a1eb406c7eb817102d6473417690f0a177117420550b98c36076a85bd14302da43c2859c3f324e61ad2858c04105aa07d2857c06b060e2572856c06d1cf9428e47e88e8a11f4a8449886b4a0fb24dc35d506b89ee4ff2813c5ed24b51426021866d0a120b54415c8cf105607d2284c50927d5406e83e906b203643c411b8233045648cc8e6918f0d164bdc9549026a11b07d48c7506ba0d64892844c60f251941ae2168237246610e4222920f283247d280dd06b241e01dc80d922d08c6505a83fd3bf23e941ae83590a100d2087c8d4907f282e08cc0398237045647348a19233231e198c84384392449421e18388c6a0ff406c916846923ea11b4919906b214201a42168e7ca037011c83590a120fe450c03981052036483c0348093085a08dc10f822b246646a48c78663256d406e2bc807320d6087c04991a9085a117c232901b246541fe1198175239941ae11b923320fe47d48358445244941ae83f906b23e941fe11b923320fe087c8d49083085a117c90783f1204d420e025908180e2024a83fc68b20fb087c8d4506b846e087c91991a920d61a2c8339027126249ec91f9224a0d701149128759043e08ac8d4918f0d1641f48fa844520d541f6038907d085a024a83ec6630d1601c435a892f04de483c22f8092a0d7010c33186b5126249ec95083f32602122412a9372a04f08ac8c786630d6d406e04891f5245a428403386610d1608cc8e6931520361adc18390f11262450c93d92a1020a08ac8c7902580864fac0fa850526cd12f6345820c896f12dc2da84bc85370a6c3529290a0474e2491f452387860caa28ec5230a394086282901f859a002a134c26920331b5404d50178822134280ac2bf05ed3f7e163916a9d0b16ec2e184d2842f085c73b4005843e0012741c5c10b96133a740c531081d39f63448661272539ee323870e9cef185c0e34e758db2026e04d82529ce716046ce4e718c360752729c49525f939462f38624927311fc2594927878a0dda492c61b03a512be257840e919717a43f34845a2fe4f4240fc8e710bd20063308e80800b08dc00247f9a53a18940ec422387e21aea004c689271d0016111842d04660014004915322c2504c8ba823322c2118c0ba918481ff1b443af874281af06940054009800a08cc111842d001241f483f806b0d162004183888b11ae231c216865f0cc24234840938508be421c9d29082801300141198223022e00248a480ff0d12453423180d68c631d6408b452fa6421d3c40f40ff8466452407f914b0cc2019421686b7125e4c0c2979321229914be119914901fe452c330842d0d6e24c493d923f202624cc47b846322a2406c85687590c3a13ac244849522aa069413880c681ff11a406bc17522a1002606b8009046645643308e771cea1a2c0328091085a1adc4638e81126224bc181916724f624a4981923f041a43f480a828122b6458c23186310d4e12fc26280fe80130194216800881af0194119842d08be11a406b915b22be246c87e895b25b2459c981916306061a844978927253e459206bc0650013035c40040058446045c002907120fa42240049083085a497a1f8c92f04df4c0c87e40098d16023c216846308be421c840901b25ea41ac498810524f6059491f83031fbe) (q (ReplayFast.packedGroup 6 0x996021827b24ee141a0d7c04d027606440d785cc845f01e49294003845e09fc132800320363f5c78e8f190996130c176802f006a00dc019918f23ea43c433a851f28150bb600182650992483c80d8fd7244a10ec176422f885a0bb413f84c508ce48b480d8fd7045e131a468c697041922063cd8795057e50f2262c42d20363f5c8fa803705db09fc11a91cd04ca08848d4800320363f5c2649225241e1a5c98680f3229a419a13fc265000609fc17642e5898a080a13fd01b1fae48cc22082e504fe463a42ad07f06ed0a6e03d829a8ab314a4440427f84ca406c7eb8229043247348d4817102ee450c878807904fd0b96919866310aa483c46882e4897b198c01a8837106a4a84494891703ea12f41c1823f0ab123461328079228601ec8d4901b1fae110403188d085cb406c7eb923310aa483c220868900c6198c01a826500064c34990922511a603cc9509067122e07d404c829504aa0b34075896105ca43c242ac2650992000a2acc68b00c212f44ae82b5075e12be144889d10a912ae30587fe85db132490742eb8a16324a13fc1050d2e406c7eb806104ca06f4a13928f0a720c0c5a14265895e09fc80d8fd72142017413291f5006e12ac046883512520bac8d48b1b12ba0c0c78b92330cc20bb41ec834485db12bc13f901b1fae428402e826523ea00dc255808d106e4a842ac82cd05da423278bc235095d2c6e25782eb23521a2c11a92328f3f1a2c97a462f8c9e1e6a257d1cd095e09fc80d8fd72142017413291f5006e12ac0468837107e15640cc81a520ce025405a8497244912be13f901b1fae428402e826523ea00dc255808d106e4a8493d8559095e014c8c7866d0a5b4fac81081f4895f09fc80d8fd72142017413291f5006e12ac0468837254249ec2ac84af02e2450c08292f1204a14148c793eb05ea19a491d44af84fe406c7eb90a100ba09948fa80370956023441a8929106e49ec2ac82eb2352002c3cf8505228618bc9f544ab895e428213fc26504fe47d2132c55905d646a480d8fd72142017478b8f1b0a5a12ac91693bf24662c6c8c7803504fa0994257d01b095e3f5a13ec663006a1a2c02e8837106a4a84494891703ea12f44ae82b5070609e413e90fb9156223c1304b1b85d646a42ac8055095648b49df92330a4e406c7eb90a10d0244045a2940b0912483c216922521fa03c446a88b391ee1d6427744ab8ab2428480d8fd7163648cc91280f1116612aa58dd01b1fae428422a84af095712ac29690670ab2015480d8fd721420174046817302fa00d48a191cd21f6463a262c0bf001512ae17591a920363f5c850805d106a4dd44948937095648cc3458455163625748ab9163239912ae41a93030a5a419c2ac805505d646a40018f1d1e3219cc91288b321fa483c22e90bb281612ac262851e96374dd449b82eb2352406c7eb868b08aa1ada296c55900aa0bac8d490a120363f5c29692330d162c6c9f2923b0cbe4594916845503e2508c35b51658a5a48cc2ac805516364f9491d865f20363f5c85080ed012a00c402e8527281610243408489231e459441b8264a2cb406c7eb8031107e4a8405a81f50332407a58dc2eb2352406c7eb852d24661a2c850842d03e220d4494805d12ba4dd449b9163163647328b1c2eb23521a2c2ac8055060e450c35b81050cc6197c8c7923b05ea4aea58dc2eb2352406c7eb90a10a5a48cc3458b1b03e114b6850901b1fae03b4018855905d646a49df922d0a5a483c34b843f261914b6339855900aa42ec23f85590ce6015422e940b0a5a42ec05384b88ab3406c7eb90f122ca43c480d8fd7214212bc11a923305d646a4345901b1fae00cc850805d0ab2023458dd375126e489458d91578cc608a48c751058d024412132c2650119455628293eaa04b19b4812476f8ede0b2a8a8c6150ffd452e4828546a29301442044b4588b62d12880c68100ae103a83ed37520f9405e3319016a1ff094c1bb507f8db2094a175c2eb044248ca18cc61516b10bae850901b1fae0bac132901b1fae017410c918f006a41fa175c2eb0432463a175d01b1fae09949ba893705d61d1435d42eb80060a4c80d8fd7214201743528663006a20dc95081f5059a08748e6827b24764bdc8788319241e089426282eb0e862d661e287fe85d7193c31f82eb203644047eb4319906a4c0c80d83191fad1ae6327863f0f350c6622092c883e300c402e9450800707c491992390632000c9ba893716b248e40f892330d0a1ae218cc74f2449000e87f914316b2000c833923903e248cc342901b1fae452402d806100ba018c8d490a1241e48943a7902323ea452c91681bd0631452e2af845b23350c6680d8fd702f205f487891cd06324a3a8a4cb5920363f5c0019067006202340799224a1ff406c7eb90ff231e05c411491cca20b015ca0550ff83e248cc91c8b590cc6406c7eb800320ce017c91290f580621a14079874f202f4d040464b5983e248cc2acd01b04ca3f5a178c5590aa61732001c1f12466406c7eb800304cb114c912400383e248cc132918f0cc648e434282f100064dd449b935285e3406c7eb805b00be018402e9143235242840de82912671000e001901b1fae02340f8923304ca463c331800316b2483c91c868520363f5c912874f01e21ad48508931125e01f49508929122e07d412a82cd12c2) (ReplayFast.packedGroup 6 0x65c0c980eb052a133241bc13b1c3e20840cb819300fa0a7c07548218b9606442dc8197018e030402884b2897b04ec70f804f0322065c13580c084ff37cc229844708a251647828ecb1df6399c9df816b1c8d04ee25e827f0276086474a427f897a09fc6f985cb0b72029c25c842d088e05bc765413b897a04ec1168f04827709fc6f980f3006201840468835260624a441b927b097a04ec7188195032e1a2c91f895d1d964ac403e80791dba246473344bd84fe37cc01880f3027636ec0c48e8710423c142298663107a3a5403090f5097a023241ec13b1c62065c0c9807b05230a4407548219042088474a48219d0e20f4765882106e2029c1af82751191208633983e304fe37cc2e585b9014e12e42e0836d0b8e10b421d84511042102c4878edd1df624b400880170d3a4b3429292b8919309fc6f98061006203cc2e585b9014e12e40c8808d106a4c0c585845d21fa3b7241ec27f1be600c4079844722be233c110883d1d2a0184046427f827638c42e585b9014e12e42e09453052a0a447878e95099a09fc7658f130d221d3c459c445204504ee09d8df3019a172c2dc80a709720dc40ca835f0b82065c26783e500ee09fc765849711662a0c5a9802d009209d2459c5cb0b72029c25c813b1be6170406684cf04fe3b2c24b80ef085a1194782923f116623225a9c5cb0b72029c25c813b1be6170406684cf04fe3b2c077819116a63c4e11b8f0496a711145854a83950608dc2228f0484ff01dc0258b5308be1914205413b819a172c2e084d31e323aac13f8031032a06444108219044207c47438f05106e198c93d92a103ea457c13d92f7059a3b2c7898e4700aa14c409d4f19843a09fe74a805d01de025494a8f0f104207c498b827e904310ec22984471dba3c1476586278ec24f6a13fc09501de017474a86271cce077c01881f1106e20d493d92a1260643f476e8f1912ba0c043198f051042040411a8e471d5609fc1168e8684ff172c2dc80a70972457c13d8ecb04fe015485d4f1980620c1c75582351e0a08a47438759202d189e74a803100ba51640f88837106a49ec98190fd1dba189c494895d0606515a313c6270d161a547828f19110611749c68ecaa8b310ec22984511dba3c14a038efaa8af20d49818195032643f476e808102bd4a5614086912529405e229868b202d515630281baa8a7065c0c9807101d55146353842aa89f197435a544d96d6512e5bb880f1699512644988bca48349045894e2b9c56512407680ef1bc951266de80f11c2d38ae6e08e0301e638aaa22c1910326075aa21c191287b064c0e8468f88761a3a951d2d9085a19bc34c92a2a86f378421c8de4a86b12444735433a83e37baa18c1910326074aa17c6970839423e331908e9d6f10e42228eb69d8f0f94266496d824225b25a9c195032e0f8c025802c964b10bc7634b0b96a62c2c0598b24a85310b4365452da4f64a8429653aba7561c52a10c66f0e26191c36553ab86be16e49d5525380a6494aa0fcde10866376aa0ed41d089a114c75e541d9bca11146ed540fa54224c43594b2181662c82a06c64f0e2d50162e585c109994ffe031841aa7e31b4498c53e5832a064c2af8160a7c71a1c35b53aba7561faa9efc61d15b54f4e0ca819728094f1e3238716a77333c49dac80919e54eb644588d708394eae33886caa74f126c22683f29cf339e402b804b1b9939e66ed80491cf14cf6216933c9c1f4e9c24c84951c1d4e9e70b849b1d794e960a381b6922b17bc1cd8914a74302cc0d0539b8de21bf432c50f7883e03a487b5399915222ea9cbc7d9271f1b5c2e653898bae3c5a9bfc15302b200b29bdc5fd0f9a062c2eb88aea6f313dc2c78532a4a70bd4929537187c60f9c259536f8df61bbc32c536d8f121e3c32c53678bf617f46a2535f8c9218f43cd53538bae4bea9a0c67d12d6502c995c0bd0361098e2e185bd0ae1097e131834b04bd4c5606684d6a5f70e2405681a0a5eb11fc25d52efa3ba3ee421a91f8a57710bc2238f8e92db176c3bd87e112da49da94fc2f1099d4a261d087eaa4ef13d42bf8510a2cb17dc8b25275a6e20bda92fc37d22d1494e33f8202891716ac245850ea48f01f4215523b8dba49f2916c733245948e6190823aa467182c916c3c9252d48962f4927ca41f13fc08851f5872a49f28f9c0b304c1473630892e4a353121c052518f814e096a317c6770c5e1c4a8c6c6492731461e3b88502a30b0bc42cc5177a2de0a228bac61525c945ce3e687cb1ad945be439889e8347225492481a2a2db19fc33d87eea2d308fc1305165874249f2450c891114245928b3c34f05b94596130835505b9458e33b93dea2af209448846f38dfe1bcc32c508d8bd20e7c30583c524fa1ffc94b86f7211942861cf90a0a29b16f425c51438cf2502a885c39f21e317a43f550a18bd23e0a846c6a1026d419e16284fb022140964348900a04307e417c501b89ee15ba7ebc4250cb1132e32084ca9f071c0c93e4f1d8d421efa78dd2f90f353c5e08d819e97d3169c25149778dd22fa2458c8b112ed324e28d85cc96870ad4455496192c2127a58dc123034525864788864920f241c4bb450790a22162265c64f0e1d131e05880d503764bbc262c84f10e10bb617684c500de01b47b044c585da3e0c0358f6685db017c0308063221509fe338867323e5))) (q (ReplayFast.packedGroup 6 0x221493d92a10a121c4c2448de50e9e4bf45d68ddb1cf20154201866303ea37140918d0e807305a46f7820b283a082c21681691bde06540cb80390cc6197c6e68dfb25624ebc6f2844f1bd500e61f5820b085a05a46f781011bee1a1409d80391bf625ac6e28de50872113c3a78de11bd614949d79143085639e42ae855f1bfe372435981691bde24c449792a112524bdc9c18dd504e708746e8403987d604046fb81691bde00e473c852d254224c46f286850e9e1aca01cc779041610b409d917d1b7a0f8c0b48def020237dc342835f06da50dc8a18de5089e1d3c6f585271b8a00e4139826d22e209fe11482fa84e737144678dd10ef206541af836d032e373417f82db14a207d4016887700b601f44948292841705a46f781011bee1a1409d81950322065c6f2874f125a06bc6fd865f0d6a24c449992a111ee082c6ed83e30cf209cc6e686cd0a5a00b413f89cd142a1c4c24484b11b7a02b427746cd8e9e1a1435a892f1252004402d852f1bc2233c03e8dd10527166c6e0427382d237bc3a786850d6a24bc4948195032e4ac4114821900b637546e8852f215e37840408dc8841705a46f7874f0d0a197c35a893124f604ec14990231b9a36f41058272835f05a46f78df70d0a37943a7892d0d9a376c3309023265236f4498927b254220a46e6804322aa06ba414c191032e494c0278dc50192010424492fc835f05a46f7866106ea172c0ca85c10b8e010c9f581f5059a06bc0908dc48d9b1b340b48def1bee37943a7882910f124b60b48def027609b4284908f1b9921e6292819112d62f146aa811d1b8920a62e585c108b61332366cdf702d237bc6f2874f0b8216e46f586250c3a36a2105c02f00a6082a296c02f00aa07d416d8dc48527010c74a8dc5032214b2105c2eb1b8904060b48def020237fc343813b0da217041b387ff0e8609dc14982951ba23704033820d110e24a49b5892f041610b449f8dc0841705a43668dee820304ec36881691bde0d7c2e085b9020210b410583e5105219e422d8deb1bca18943ac861d0d762b544988137254214243884829841604040b48def1bb611e42ae8de5085a04ec36881930eb220a43458dd127ea37246ce8147184520a60b48def0eb2198409d90230d6a36f4498827124f612f4244892d005e21e2284c1691bde04ec12a82710a11082e6f08101085a082c6e890fd02d237bc21688d7126e1b365aa8de48a1309b46de8dcd0076245a105c13b0da204042168de10a121d0c10581e50da20d7c2e085b907c619e498c81370f661c3c14d93588a1309dc1498eab1ba104060b48def1bca14246f281691bde1d64366813b283a50dc227917d110613246f58dbd1b9237042ae809500ca4c8c0088083275e2d146e88dfb1b8a077c345865f007204043598ae7105124fea0e917d1da11b366f281691bde04ec33c941d0a131d646b1420b9bc205a46f78ddb283e19849aa892f04de37449fa90ad1b9105a609d866f0ec6142434c9429027619bc3b186cd046a3754284822d1b9a1a64368820b1bc208846e8806f28264b6471890fd1b920c0c13b88d30e863b646ed86cb07c6172c0ca85c10b72064c2338de5099e18946f5861d00f205a456d87b10cb11b366ff8509041637841108dd1027608d46ea830925451426105940484cb37fc6e8869700de06541b3836d0326375419493271116235c20e85390a8a372403c8168841708846f28dd10d3a04ec3b181970326099403e84c91bee1a44284822d046a37346ea80eb04ee0a7c49f8ddb0416371476e86cc8417387c0b688771b9224a4441820b061237fa49fcdd507ca24fc6f5898502f637124c2cdd51b9a06541af836d032e01544b5802d1bf60be416b898514a2139c523493fa80e4efc6e4816d1b891b362e585b907d612d49d54509899237dc03e8197032610b4230845d1bd603ac6ed8de50276172c2dc8277045a08d414f8dcd1baa010c2848dc51dba36f425a915f0c4e2314366893f0ea21c9276ec13b009a21e2132cdd11b82019c2e085cb04ca134a768ce2b230236f2132ced108ba376c2308deb085a04ec3688de50d3a0f9433785c10b7208b411a8dcd1baa09946fd8ed9110a4c9c6ff876b0c4a4f7c32c4ed9808649ec95082571d0e122412a86269da31a7409d876325a93b2e994934f12624a845a94eb79d6e3b442198ebc84e706440cb827301813aae0378e3092b701bc4ad4e9585d60b6c4154e87808619b49804e6780424c92723c5c106ce4a5a718c6972505387e33690b0960f048408e8b069be7046c0cd4dbba7224b4a5a9c12103e92c9683e808c95071224496c66107e523263f5871090f306440cb8878906f20dc7724291832e064c148487984e2030241bcb251db1189e3b1866f0e2512f61af85b90e2a1c4c33b87ea84ff06540cb86510ca600b209dc13b1dd109f6023813483134954980413b8b96170441b84cf10f204ec70f80510312117ca0a41898276387c43c805107c620dc71884bd1d0e36ec0c48df3006a03c402e88c9119e3a5413f808d220609f478786271e09233e0ca819703ca020c01648c9906e3a0a43cc5b90b9612cc76588371c6212f4743813b1c3e20849968255008a37cc078844700ba19b40218879260120de41b883d00f63a5476e883d00e237cc21d80791cce06440c9941326fa3aaa41ec5cb0b82) (q (ReplayFast.packedGroup 6 0x672052c0b7014952ae1c686cca93f527c437525d871a4972996c42109a11bce379932d0cb152a63d3814b1ee1529e27a8adaa94b4a1496e54a388663eaa2b9c4c90ae5528615f8326a93f216c0c2523f80e648faa4ec4e3094525c64b887e0a9374da473b54998d36200aa4bc2b31045525630784cc8907183c2415493802603aaa48c5030b99523e38d9174a91b24fc92180f4a9135224658548ba04a49daa44c805196d521e27380faa7bf4f7ca42c2a91a8d520e38d9296a90301cc0b2547f86521e843fb547d885a1adaa3dc04705f94f7e1e793df28e1215e4538856a4c315fc9305479828a0c429efd3df1b5d51de2c38d8aa2bf17c48af546b8c1e0f143dd946aa7bf20249ef54758c0a4ba2a39c0bf0bea496aa38d1811b5d250e30c83cb128551be65a8c1f21763472a36c7bb100551ae3988802a8d3224c43854678e3e45daa32c39b289d518e430819aa8c320346d4434b86960f4aa2fc6f122a5517617b837703d608f412d4483890615baa2dcdbd2893512492f54598e0645929a7c2610dba1b9c85a8d7aa48b498c09b494392864d3c8b8471d815e4912123c2470e3a0a22a2bc36504e9514e30a928ca89f1c0485a544786fe1b32a1bcbe30d9a35e2a19c6150e6214b2a14c41f09a1509e30b873501d24a32a0fc1e92649507624d91aca29b16c48a64d6f8c0a35ba418c83101f5463e1cc87cb1122208c81182b3231e35daa09c6e5047e09729b5d36b19614c6605f9318a80b491c26953ff878a4fd630a9296a31f0bdc2fa81eb231e06c2933d26710e14da6072936897634a3423f80e517614fbe15988aaa7cb0ed40dd40e381ce511a06ec0e301b94f8e0fc823aa7bf440c6d853db82564caa87ac0d5076a43d29e9d25f2793224c43253c3972e1b3464c53aba67200443e353a592d646029d1c3c5274318543989296a62f4c5c43653938f2a0bea9c8c89910bd4e36092812b00594df619c8d1aa44b17b4912536b81aa306a9b4c0df0059250e99a894300f612b29a7c29b128601fc0e3534186d60d7417c40dd81ba00b299bc2c30eed4cb624286daa64b0b0401653198bea06c298bc851211d45563dc9154906320c445f44838b861332240c4810906094a410c5b90b96208425c52e1809e4d2a96ac2c306ed35be06a81ba97af2f5c3668d6ea57332cc06a8c1ca563190431e87c4a0fb41f417f487b927a21ea763c3e71d8d092e931824aa49b49341e952a380a2103a94ac02302c94a263b88658a50718543fd523f80e212b2912c3f90965466e04f8252a303204c6d451718c320f2c401515f825e06c28aac7b30cb1440e4b581d8a1fb1cc43b250238dd2408a87ac603037542ee06a88c8a1630f0c1bb50af829e180c0dc50ad8b8612ca847c5e325f541f61b58274a04702c413050218512226445b50178e561cbc32c4523857e148a78cc89304c13c5e30784d29e27107c2b944c7876a131a172c04d05c93c3e3048a5089df10cc277410188720402782c0672529168e345944e8917168c245452f887214ba77dc439274539f62198e7c9aab19f46aa4bad88fe2eb275bc65f27c506be33581ae906f3adc41b496d870e25b2774c60327493b661c28f169da30e5c8104eab80f2509a06cc06101b1063e01d915e8207063c081447d87be11f2456c3df11593a561c48dcc9d0318249464e798c12394249fc38d127d38c62f3925a84af010c12b48d180de234270fc44b27850bae02082ea9bf701cc9a44b4580aa2d125e2c61717890a4e1748292852319f41484df7872a48926f5c5f72511375623593688107020c8cd4dd180ae45c24afc3bf25ca257c3ff4dcd8bc24e826e4c5e110c24e826e2c12d036137062ed811d071a067a5acc60b16b136f61be83d29aab101c2fa93409a4f177497d46cd8bc21b325e2c3c701d2071a5d8c4cd0b9a158e353856308552eb69f784b48e671ccc0654b5582b6261a56dd2e103712a0e0dd84c501f5294626985b50c49291e30181470371261630c83cb0ffd25ae39880ca927f178c0d0492d976202bc69348cf89c603e2464c145036921e603d93368a5b14b4269451f80aa147c8a1470d8e1a42d2414c61b03b11b3605781a08a5b4ce403e84cc8a130f2439987fc895b0f2c9e4430586aa0e9c1e98305050512a625484ad0b9913be344866126aa00dc498892f24f64c0c9f5857f27fd0a4e083876e852301547404273808619b49f542658bda11fc835420b828e052c60241af85b607d201cc0390322064c0b4c2af03a10406037852e807305a46f780390d0604046f0820b00b650dc9c9810102d237bc105943700b600e4331865f1b9a37ec11482191baa37446f281af0d421d644b28dfe841704046f0820b04e600e49e9868302d237bc6f2843904c909ce037827284cb4c8473e88d71cf224dc33193548417040474181011bc200e40b48def041637943a78df70d4a1a84132420b80724f4c01781010c8e18f434181691bde04ec1488ddb2866082c49689310e2649ec541429182d206540cb92b1052208ea105cdef1bb650cc9944101807210a401c810127ca37ac3518df70d0605a46f78de50e9e113c49680390d4637940b48def02024f946f5844f035e191c31e813b06be16e4464410180724f4c01786a31bee0d9c3538dff0d563744323863d02d237bc09d819106da3724198830d2706) (ReplayFast.packedGroup 6 0x17dc1cd91651bd64064a5a545b99665354a6f946f274a519c2fb839b012e0ccc8b28deb0dba0bbc0d880a728b6351aa64c5f703224594a5b86d10195529e2f990b50dea52daa37c3d9012d4d0e0569342a74b36bca3794a7274a519ca3781c91a8d48fe91f8092a7b717d41cc93da976345c430c87d51761529e6d7946728de0724a4bcdb11012351aa37c09707b20762a33c09707b2076aa12c76b24da1e529f7c4f70a6e14d42c7917ca76713fc2e6537d8226061a8c0d24b113206d4141813f22ef081419350b190de3f5e42d818292cf1de408992768353134c26884851fad025e04b8399032245dc3ea81a90bee45944b383cb019649ac36894b6835336bc85881a923014d1617b867f05f54b6e9a280fc835306a48819176a31f1854398847f0a5945de6d890b128c2259c8bb8cb3012e06442fb93df22ca1b7485883ad0732513c48a8deb231e31ac6de88b91122497c0588d78a31f1bbc3c486770fa62b7c9be83c3110249ac129936f013e028c10a94e3294207060e08974a2ef36c485888091b5d42c60d48d469b57121438b4d778102059265ac47f09a61caca644ca3857e42c2615c3571add259e0ec81a9812e0e640c881a90fa617dc6f58967077e49ac3e9942529ad259e04b81c9183a4f7c65982af012e07246358c21047e03546d893b322de35ba0d4c097039230aca6a8cb3047e06a460f80d5076a1854972871b0512227c43990f528de211c6cc41a9812e072460e8097055e259c61594d51966328c1c587cb047e06341da8cb510da208c15981a8996b0ed465a81bb0bf2525a0d4d4d5196608fc1c58097073230ac1df82af12ce328ca41888f20461f540c882fb1b2a06a40d286dd0dca496c6bb4d9585f20ddc0f5823d04b93626301857f294d2f5e06a8bd692cf36bc04b81c9055e30aca6a8cb3183a08fc1c58399077e1de406a9483111e259c6c486e522d21f8405385db22be362a6c4c3bf047e0354a4188f9076a06341c58cb510da21c48c7889d022604bc1448d890e36176c97292770c22365265ac3b5217643d468c88471b29328e0e492b898570abc04b81c918564b6c60f4c2ba7be025c0e482af29a232d411f8c2101aa4b746d98dab17af519c6b7435790e60d5a0bfc86f10b605fa51ac59f0fc128c62c383ed0a1a16ac24e448189020dda3f1c71b22ed0fbe26280f4812f025c5f1414d8be6053204bc09703b5053638087ee812f025c9f7839b0fc624543f487eb0dba17cc5eb94d4812f4f7c61582af196202b41c48a3514624fbc1cd87e3059a24543f487eb19461b742e785f31a4e326442f886509c6213c44988f112c6128c07e84a104c2097c2d5809700ba00d41f7835503d60bf417c8113057e32140fa88771086206c06d814d02052f5e1c480ad047e2f5ca6dd3c904c153661028328a99b19ec9385497876a06341df838f0f960e2c11f948325ca223c38d9413051207ac44d949705f14fbe9f78be2a8bb0ce41e953ef83b636bc65982af071e1f8ca6a80ad047e4fbc15f945ca91301e40af545d87120be417d81eb022651729f7c23f015a0e240c587cb211e217c432889304b624ac0f58d1905f20ebc9f7545da912066a97ad25b09662b66028934a9583184c0e34a13a99a351a3f1c7e303b5272e99c801126951f8e1c794e70fa64bd41df943124d6272c97a94e703a650c430c93df299e284c05687d3071e0efc93587910fc6535a555c6e720a51f8e3e9802700322b640159263158203042f987e3023a2aac3738ffa94271f4c1c783bf24d6284ca6b52f597c6539ca6e878f0f121e449ef8cb325ea31ac15794db047e217c44c93b39b6236a41db871f05114bd61de838f27be0334635823f29b2064c73b80ad071208fc0c587d31b6236a46c587cd076e349c42f88651156224c159826128ba1b7437392f1276635e402a85f325e9536605683890fa60ef40c9926b289e2f5c432889304c21b7493e85b10b6a2b7ca6c54e797c6539c6d754ef8bda12caa76c4e701f953ae43194e990b60602a73ccb329ce5354056823f211e2194449892b1b51539e0e983bd274236bc15792dca9cb185c94654e38c26056c0e354e18d4e1f02a6fc3af076e347a4e5c9cb29ad520e1da924b113206ec14485f929055376a6a8cb30f2230841578c1d17c6035411f8389015a53746d68d8d0bba349c4b1885f10ca226444982890e960982a6ecd6f10da2144a6dcd271b15536680b84d297af0e246938bd6a9af52bc8ba54d5a7be31aaa69c6a90f8153466368c6f100a31a2a44d3c904b525c64348970996b522465a4c21876a0edc61054cf877e4e82a64c4d30e5e19649cd867d0965517e394945ea98f2194449825e9e8703cc7a154c390be52161db924b1add4f7e9ef94c30bee064415487d3072e532437b948503b20f2c93594b6a90b5214a6394cda8c236c2a65c61924c553269ef91652985526634c9498a98f4f7ca2c94c2a98b1b748b254c38552076a98ac8ed109e128c07c847b2629530627a8adb8c062b6aa57c737295d52fe92180fc8a0f141c0c354b98bba52e2997d33900224cba125c1c102ae054412554bd90b6061aa5dc5dd06fe52e608e819ea96f1f4c4c280cb0c321a8492254b585de06c2a59c11d24ed00ae00c802b026952c630a92970ffe1cdc8aa54af8e764db2a56c3970f1e1c243f440b7815e))))) (q (q (q (ReplayFast.packedGroup 6 0x227a169c66f24e10466a3682d306ae0efc8a88357023206442fb91651bd619dc3ea83a1077e49ac3b586150faa498c4af52b9877e4542169c2d3250a0d5a3cbc67f0f2d0b4e96c81d9012e0aa496c93c30e364ae41695399a1f64e6432c42d39b52339c6358c1d196636bc1da82d2a8ff01c4a498092a8f319ec10154719ba2080c33d84b2a8db4b640ec5437a792522242ac023058a215296cc11906ae40640e49342a0330f2c0c887d50742406218fc42d25b10c6e18d834482170c7c08548c3874e230aa09c611252d4f26011801d01d54a2693192890b994f0e8ba8356a733399c01380eaa7171324237531983261f5493594a68217042c165c77305952c6e1c285dd163537161ce9318817717c41ce80bb1b894e1e05794bf0d991fde1d987f6a6d703545414d6f876e35ba9a7c61327154c169258a4682ff0ecc302814502fe06e2054c2410152098296ec19104c936c60ad8bc49a3309c41584ce580a21f1a658c4fd0b9932662f8906a98d353ec9834c2189fe04441b785cc98371a9c9824b9789ba03f251ac12124ed227e43788a91135208e11f83831045226e15a833728f11f861c387e086af4b7444d81d902320aa415183571b6228d444f4357a2ca37ac1d0819107760d041518db10fa60d5c51accb3183a2e5c11f8c6a86af1f3433b809718d232c49b58ce518360d5c1c1823f184251540c682b310e24d3c1bb889d0ed61b5412983550f361c4c00d802304ca05824b4c33705b9227e04b8ce51a320ad41abc7cd012e31a4658936b19ca306c1c1823f184251540c68356913704640e48a1290e749c43688c98895f05c40da42d38dca08fc1c587cb031a12bc144889b113e22444b48873282606ec1698a34a69f21b44388823113a0acca6c8282a5eb0cd49265239873e0dda461c335118545de9e790f4a1f7009400f80ea9e330f2c3ea819324d63c6493e435586aa0acc8bb8282a0ff0cdc1884f198dee52da5a1c3af168537ce3ba84ff05953736163832899d716c49c347778a021dda66ac023002a030a3fbc6010fed32de20f84768e1b0e7c38641198232076a64cc63d0e8504661548118990b1c043f34c7d874e0eb468f42cf90a2066a08cc1db05460b3a081c11902052f5e1ca87ea974b0f14a364b97876a2f5a167c2cf03a52e1634e86588eb717cc380925a85a317cc380847f25e90b3e0ed82d112d61d6c5c2809718720b3c1ca82d103261f4c1de926b294e3164063907f01962614350861918d2138c39b9245023617bc0058ff48eb70b444b58097059e0e5416881930fa60ef493594a720fe2e5c1ec875a972f2e946728c7d269e33541c4882fa2d24f246e6475b877a0b3c1ca82d103261f4c93594a720fe032c38d8985012e0e0c65b8b9719624f0c64c8ceb10ca1b9c2718c85109e224c417825f28e209843ad81eb010a08f43579238996f0b3c168823f07060ef41ca81930fa649aca53907f1b5250dc6bc88650dce3c62168c2d118d525ce3b5935f0f810b461578be3059e0b446598cb7015a025c6738395047e0e244b987cd031637cc68d4cb7a9be32141d98cb69be7046c15a8dad90ce066a675c2b5072a0cdc08d819b10c6228c16e87790fd617cc9cc42d1859e02b404b82d11b5a33ac1db8c7c9b5b0d441c4839512e60edc658811b0336219444982610dba1b9c85a8c9892e70e246f98dac85a30d04056838903160e541de809705a233946758c7d0e3e1f3411f934f04c243ec4478895056625cc44c9249050a4bec102859f28fd4d3e36e86e7216a3352168c395015a0e241688cb71b5a08fc6f9c11b03362194449934e85a30d0465987cd015a0e240c58097047e37cc1ca885f10ca22ac449828b04c2096c36e82d1216a47d49ccc0c70bde002c7f75287916e36f27ebcfd710c50b3e16781da85330a54158409f8532027a167cdaf18d60a8c1578cb3047e4a1a145c355059e096a143c28b06a20a1a8c0c3b52301230e9cc88c2aa0f178c76c5399a7320f4aa80c761019553f61c285dd0246067a857c3b1215d53e631e879692e3178c1c68971127d4f7e012801701851e1668d8db10f4e365a3bfc7850c561dfa9ddd0351f2203b484944758cf211d213fc27f05fd025e9ef8097277653f4a8081d9054a06441cd87d3078e49ac6f591650bee24543c4878f01d2185c931873929f21c4ca82c6d309a5540e1be8260aa0353f40ed54ff802204d2a7ec2a3012d53ee00d8011018953e65e2861708fe135c2e6856512e953de0138019018153d630283b9037153ce1cd87910bde1fbaa2ac3b928a953c635e842108e5095e2168256a8ef51dc6ae54e78e6a4a32a52cdfd0fba37d29ddd4a527760762a38c4e3016203f29ddc09728e24e92127c24f01724eeaa71c3a707a552966d78097054e529296ed2dd1b5d51c6a388d46a9bb13140da545b8c9e191c3e2528797c636a4a2d908f279224aa1fcc3f9250d51c63999470a9af19dc38854d5890a41aaa68c67d0975532633d87108fef1e9c3fb47398e721cfc32c54978c8e1c42a37c15702a200b296ac7d725a9519e026804f05f94d0ea388d46a55f17b4957507fa6862e140578c58813f027c83f545b98d602b45f153a5a92e36ba04bd3a50fa60e6ca3794670322076404b83cb203349aca644097a8de07649d2946703224f7c1cd87d3012e516c15f83c306ee) (ReplayFast.packedGroup 6 0x15c46eb8e891cb608b4754836106de4e0c494892f108222142168455089a11047538e9f1d42565c6e895592209221675b8eb124a605ac71c4841845a15c47548e891cb64e0c494892f0d1608ac6eb826d110a3ab422988409c171f5c3e9844d1d6e1e5c7584885845a15c47548e891cb64e0c494892f110a49ec345822b1bae09b41358ead1c161eb473184411d4239bcad18eae9cc719747448e5b270624a449787a10d16566435a8e6f1cab1d1c75747ad806219749d34571845a15c43d68e551cc9397e29287949cab15c43d68e5f1caa398c72e86870f5a4f84494892f2b4639a2731c6870f5a1d1473186bb0d66114c3158e8f06124f8444489130fe61eaa731c92f12524f8472a4e5f8ae21eb472a8e5f00c2259422981711cc539a60b88e689cbf39543a28e5d0d0e01849938929125e05c47358e69272a1d5422684411cde397a72ec7d90fa63972737c6a32b223afa400ced71d8a3bfc35195908f5b08b41158df11ba6372c40087ad1cda37e43518de31236569421e8dec8f5b4e0c494892f1112244c03583090d1608ac4b286b3085a18ac330865f0f5a37746fe853f220a14946f64e6d8fb21f4c3a287471bea397613694c8900308acac88ddd100211146f34571845a0dbc1b4832704561f5c3ea8e5d0ae2538470045719caa15c43538e6c8ae301841f287d90fae1f540f195910cb2196c77b8e651cde1f242ae85709cdf421c73745718fae16fc3ea85c50f8215c2732c1711cc93bde3eb87d52b2a3c3476487c90896157477b55958fae1f5422a844d1d9e3b142ae87c89cbb0dbc1b48327045639743eb87d52b2a1f04700559582e21f5c3ea87c11cdd39761158e5d1ba639560b88e549cbb08ac72e86a11c0239b60b88e6e9cbb08ac176822d06de0da419387d50d5a56541838dcb1cca1f0c72f84410c7a1a0c3eb85bf0fa6171429c856f0836234c46b927b126e4b4c73687950a4a141472e866127b15656341822d045616fc2e2895d1116235caca85390ade5684115841b085a56942208e652b1e05b488285271c895696216822b1be2372c219816d1bba371c2939104ab4719743a386b2ab43397c0b88de2ab3f0c243e987d519f65676691959b90123492accce891cb63a8448d8eb29e0b025478255978d022d12acac7d50f85564e353856b0f9156463ec87d703c60f8c3408658ab1f3b6c76484351be1563692a8e86a4a319f4928558b91e621a474a53558cc210cc9aa474b8d161ada20ec06d0a8a1072376c74b0d9e0964376427987560dec15a83d304f222daac4c11d1fae52e2ac3c3bf0ffd56160a292e9066e42c2955c47f25554c7e34b931eab0717b425d558186b20d6c4418083064d55fe2dd8624a9ff0074a7f557d833a55ee485861eaaf30e543f453c58ba217ec9e29276aaef17ac0d852518bca16349285575a4ba4f3c0dc55739db24f3c523557188fe18640c987d3027a032c4c287070dea1cec944556f872a513aab6c73b0c2a13328a9c6f522a55186383878d0fdd3c5e78b84d0816f178405b5389901e5182627c37f189d06be01f81ae8eef0e149c442c985921ddaab5c035022d4ade03792b6a53f183c94f48a187062282640c3b3190155a62af9550aacb55940644c87875a0ea41d38c86aacf3e7c2228fc2aacb008c09a556387120682627c389189d558635387c8aa7719cca9d555f8bfa17fc2fd8c18aabb552ca05555b8cfa103aaacc52505f5555e1d58a4680ff01fc9a453e581aa4f92aaac5bf0b92134aaa9c60f0add5546040842aaa9f006c00880c0aa9b16246b54f179e2e10aa951c4b12545254e4a986b2a0fb41f420446f38cb209343795537aa6a3e7ca9b8fc2aa3f547c29b554b8c7a10aaaa4c22516aa020aaa3c023002a0312aa2c1090269550e2fb87eeaa8311cc1f183fb0cb154fe2df85c90999313e1c68c4ea2bf0e648af52f389f64bcaa9ec44d23b5328e0c98ca2aa770144a05553986fe0682a9ad53523ca10d4900553788663eb2a9ac441089a4742a99c051097154c6339940aaa5f1e9c6a0552d86fe0df45c44d358b0a160469a552b8bae174c2e88bc8a0fb015c83e4dc987123722a94cf352a4f3eec24d8f9caa1716c4a8555258be612ca161c2c105855036320940ca9231bec380840e85870dbc1619490aa470e64a0f82fb05f2078c9c6552183c6079411d551f82de0bf2979c2c125e54f1e31e93c69927004c00880ea8a431484649551d8baa175c2e88bdca83b50748e2551b9a62313474a8bbaaa3347dc90884411f6d383e707813aaa2f19e420352a38cf24a8a93ac39724e90d8e1b1835905fd37361e287b31b992e2e1bf837d07022e2aa8ac86b0371249e3ea82bf124d544e3308100a0fb0e5c028805520f9544621586490a05543e2c285891aad2e060578b80aa1b17542e98d32a64b49ac9928376a8e71c14a39550b8b6a1332a84c5851a714e4e17d876b268a4e4aa6fc5810b0a36122a3c5fb0a8d53662c08d40a52b006c94a4279876a063413c46558caa190c3cd54c787964c6209ec5ef0c2a04f43f3927d25ce0d6439d9296a96f02cc37394c71d2920be05986e7105d529e1da8a46a2c737ac8b19164a92708fc142546d8bde4b9c3f553c3828e42c4523430fa4964ba213cd24b114e22ac0da8279061d4b6608c8b6a92bf0ad4411489f832217dc92243578762)) (q (ReplayFast.packedGroup 6 0x377434586610446378c136800100ce370c13786b31cda13246fc426f8d1624c493d822b04de1a8c6fc8e6d1bce08ac45992fd1b7e1224135c04f04d61f1a137c3e50fb21f5c0f186590cf637d47298de684db08ac1118de30d161f5c3ea826d125e24a4993895d1c020c0cac9426d8456088c6f180810cc21a2c3cf8ded0abe09b470088fb0d6610b473693231bf109b63eb87d50ae1088e9aa843300de50fa0bec1f102fa018c73e84410d12088c13686ba84471104031943e82fb07c4004817303c605f4745806104464f84494892f04de114c75f426f8d162594136d3950e8a397476642239d721f5c3ea8ecf044615ac35388830cb61f24216878082fb1984226817d24f624c435d874b0e8a397474b87551d1d05f60b9800904da09bc226817d05b20fc474d82eb1c6d0fc622686610fae1f5403088c7060605dc2d18e3d0ac255820bec661006e11341f9848927b214140b9800904da09bc3ec87d303c6014c08283f100c205f44638303027204d40ff81f90e2e14c476f81a50f5a3852298c7d90b920dd42df85b707ca35dc60d855f1e050fc608280530fb217241ba85bf0b6e078c7468e9d07ca306c0ff813884df1134330836906de1e8434383290d6e24c4497927b12524f847468e9b0102387c1758e911c6e157c959426d889a19843eb87d30cfe09b434386b7126224bc93d892927b24f84282826e84db19fc22686610fb217243eb83750b7e16dc3e981e304da0f9432c8c1b0d061adc498927b27b20b6428282f50f3909b622686610fae1f4c746874b126249ec9ec85050f29088e3ec85c906ea16fc2db8ecf1d7208361f28c1a83e30024106822304da14c40b985a3020a22141f881f10cbe05f478041f188821d2c49b817d26ea4adc0f880791c5d14c62d185310d1d0fc61f895910fa6197432f8e251e2a09ac25893c687e30024106822304da221422083f10e951a3e34087d70fa61e7417a85a382fa05dc720426d841a088c22080630d0200243eb87d304da168c74d852504df1e7417a826e8b4756443418dba84df05dc71b426d84460834ac88681001205cc3eb87d304da1a8472f95910d0609bc220879702ee3932137c4412b221a0c3408057020a149c207826f1dda3bbc4ad865f1c5a01e495b426f888209bc49792d31e3e1d3c34785a31c4a12c478a426d841a088c22095910d06002413687471e461e5e1f892d28e8f1a043eb87d30a4a1e7417a82d982ee393a136c441276d088e1068681045600243eb87d31ba6088c72f806f2b2208ac1b0836f1bfa197c3a391050a0a149c6e3827f05b23744155826d1bea1e5c4aa8e008f2f1f4c3508df91cda1f74677474780de10b447d8de71c0204043508df8844708acac88ded087a4ec470086a11bf239b4111420d8d020f8c11580090fb217241ba85bf06d216dc1b781e3041a374c6f18c1b0652380418495910d4637e42df868103c60f8c2db87d90b920dd460d8e010faa1fcc692420dab2200243e987470f2e08347468edf00c209b49e384b11da6385422980f300622c92106c79700121d1cac8868107c61f642e483750b7e0da42db87d30faa0dbc0f18c1b06520834400826d1cba4f1c15784b10c4a251c41d8f031de618749d249478faa3a3c70280f3289920ee030830912ca022c5a348019d2e000c77e806108aa2592106c36106de565c22d91050a4a09fc6e8826d04191e5e00487470d020f8c3ec85c906ea0d842df83690b6e0dbc0f1880118360ca43cb959708b64414292827f1ba20aac1548ced1a960cd46904797ab2216fc34081e307c616dc3ec85c906ea306c32e868310761e5c442c17d1d2120ee0be8f029003197400487472b221a0c0b98e8d00c21e5c7718801125e24a44ae8303107605f476b483b8faa15843e14801ab221a0c32e87971dc61a84ad18ee08f2f4e049f04747ab220fac3a28e5d0f2e3a3476f80610cba1d1c77086a11dc623ec2168455220a200429381771c791e5eac8868107c61f642e483750b7e16dc0f18c1b0d461e5c790874700051e5eac886a307d61e5c7888e990cba018447d84551002565c0bb8e4a8f2f1d1c0be8efd2b2e08360bb8e48801305cc115836906de375c744883b1d3e56440048ea10f2e1a7435183291d523abc4a395910d463abc34e8ea90d06018410695910d3a3aa435d84531d490026004822d1d5100261158dd71d12018422088850011210601880f3011920ee74488411d4208b475486610456375c21a869700c220ec442c7451cba1d4c75648418fb21f5c0f183e510823aa433a8b8490833a240b9822b1bae1e5c759869506de0da419483e5089a21043518eaf110a4ca44a3c7450e8e3974756488580c208364978929041a036413b89591c5121061158dd7006e1f643eb81e30cb219ec0ff8ead1c1624c493d8e531d491e5e3eb87d50ad615c635387be82e708ac3eb83690faa0dbc193822d0ae2375c7448ea91cb61a2c4208eb3110a1e5c74f89471c723a8435381730f92157475349478fae1f5499487451cba251c72a8eac9c731a2c030892f123324a4981891922f11e5eac886a11d5e16fc0f183e30b6e1f642e483750d02306c750822b1bae08b475487d70fa6398c7588e3903f21e5a731c65f02023a9271ccdd106c21f4c1b7925302e63a9c2929392910b11342208e9f1d421a9cac848418456) (q (ReplayFast.packedGroup 6 0x260a325c3e30c96388424a8e108d6f1a3c33f84ef15be08140158019004e188c31080c312fa0ab44ec86510c860f8c38b89ad1c1e1ba40588e2124c519fe53b867f12c21a3e2778adf040a1884311802b0fa6498c1af875f24f919fe398802a8cab25ac0e8448b89ea047424588e68c97081470b8e190c46188493144ef89de09bc01544ef855e00aa25ecfe9092e4292137c6b704dd12ee926955687d302bc175c5850e1d09be53b880f15fd032657f880715f100ae175802b019217cc55887688193255471b402b85d62554015874715bd00ae13787c905d619fc00c83e707c6009c01584ef09760fa471a80c8897717a4716835f24f900ae015888484df0bac015826f09de2212137c7c90ca2190c137402b931a1f24175867f0ca2190c25d802b1bee09be25b8712805700ac4c681d2805712f4175867f0f92263413784bb072a0efc328864326322614389802b0b2e55e42b08655226a43841a1816d238912f633f82eb0f92263425d83950dba42d455b8a1f0dce2ba225dd4f71c6e0fa63ea860b0c461944321871107ce0f8c93184bb027620ec5778a230dce2aea137ce2f131a1f24137867f05d61f541f485ef23ea194425b84bc84df26343e482eb0cfe1944325864307ca0f8c38894f71c7229f456f85e50b2609bc34786cb106d38e61f383e32b0538de53e8ade9c5f1854175498d85d618542778adf131a29f653e8e2f15dd29f64088ae8910b2a5456f47c995d20bac71b87c9039a1da23e4ce39110a1f2453e4e3990262be4442c8850ed138de56f82a9152938be4088af89c5b17a4347495585d619fc3b4862315610bae32586510e860f941f389550c120baa4aac64b0ca21d0c4aa82a303b126f64058afe87d30f9c1f183e90a3a14844de4e29823a02da417c389105d25561f283e70c2e03a4267467f87c619fc1f2895508dd389693381ba896f194432183e707c653dc25a84b70be61c4254aca77102e2ba233fc67f1529242e2eb890a9c3f0dfcac44e1588823e72705d4b9023a141a702c61f11e2248a6fcc58110d6555a6f6c39f24f92ac60c98ab09baf051c8944dc382425612485c61f12161dda435c86b0c3d36fe1da95729b77052cac44d778236060a35bc3e507ce185435b4c1b8a5206c2010c2af039200844c64b85876a4daa592d24b27c90086010802701d6192c32883e50c2a1d0c2684ab18faa532a54fc70122c92a661cf87030fd12a461cf8f8295170d649d04a87a9fa298e81285109493555c0a390b0945b1c0c8fa4a199e723e8c24b8fba94170e840d84a05a006444424b911485f70e3c17d49bd8bde14da4c6c7d3032217dc93142fb857e0cf417d4965857e0cf41dd83268ed30f9401083e7004e1854942930a8e1f0474abe4205840a1da4387496195fe202457c495b8bd24f42387d3d1040a19fc1f2802107ce009c2d885e91532133c3cb87350e622a7c4048a63039a03aa102c20507ca0f8c3878955846e11c23e4c81314ed1c3e32187c9040909be5438a910ca2190c54c870f0dc604ec347826e910b17a43e983e707d222124a3c5e9277913be0c885eb0d1d08161f283e308de1824312867f040a298c0e789bd00320084049898d07ca0f8c01385e50bce2a2c0158a87018604740578ff31fee3fc47fc84ef1e4d081630482050bd61892102c67f07ca0f9c30484cf137a26341bf80cd0f2e1c6c1e780210032024c0e881bd178a28b410286cd1cf22a1a102c3a910be214444c88b905120a1c1e9823f040a0ccc19d8a0527c62922442c193110920ee41d8ab10dd2286241dc6e30dca282a349c6070add19fe349867f07ca20ec2188449088608dc8fc483b8d2619fc11b83e507c620ec8e9844f239d20ee21e843723b91a4e33f83e3107608dc34948fb8bd2231e3038624910b18342e648438a8a402a41dc3e507c6474433f91f7088a08dc90046938d26476c21992108d2710e421791e4883b1a4c20e4801aa6a10fc22a844b23a51eb6218843d1f4119fe33f87ac8f93192c36547ad87ca0f8c3d68f9f1f5a10bc7db47ad87ca0f8c3d6843b088e47423d6c3e507c6476c21a91f68f3f179c9b847978c123b1a33fc67f07ca0f8c3cb479d889a528a3cbc7951f3610dc7ce4795888610c47d5467f889619fa3c0c74f29551da61f283e30eab1b24237474f815e258206dc84301b51d2e43188fd0a1d1d1e1f283e7156e137c30a8ae90d6f1cc4266468f8faa182c931467f87ca0f8c228843f239d0fde28583f68c7718f432387128b7f01740788453011916de33186b48b4717a45eb45719ad6201c6b4456b8ea650e2298c5930c490fc62708d7c85d70a54267406980d24b220fdc4f5214649da0f8d2790c3d000610c800082e71aa43df400184520002004c8690339000611681f1000200240b987d90fae1f540f183f12b223b241ed82eb07ca196432d867b0cfe07ec7838f090a6215ac3df45319d26077c1b487d306de0ca4786869506124f843b4888d1a46310c36f863a85d708b400083f12b223a4c1158edb2b1e0bac3eb87d50f7e1f0429c830304d90fc617586a70d4254fa175c001045a3a4c004836906de0ca4786830905d60abcacf42eb8fa61f546908d25100a348a16ccd03067234a2137c805153d09b696b931e83e30004115822d1be105f63ec87d707ca2e12000c00902e608ac0f8817d1ba6) (ReplayFast.packedGroup 6 0x279c76f862493cf007c30393771d151e5632681e5002e007c01481e304760ccc9cf82ef0c4a11e475c860708560f4c3ca88b7153628aca4289e695cb290c1d0815f0bd2072c8b28deb1d2e06c47368e8d03ca005c01481e315ca3a2487d875f0ec6251c76f939f04752b961e782a50799057e7368a431d1a057c1e48ae49c1f16447894a5d883e383a0afca43039600a400f8a431d1a3b5c1e2815f1cda3b1c8b290fb1da60f3c1d085e914ba27cc51d814501aa41cc1a28d1929693b5e5728e6c9da737ac5214e9385de0d12736ca43039e29ca521ca4314e6079c3e9839503d23a3c1ea83770b9617042d181cd1cda17a43128ed3054612d487d93851c5539b61578a4314e52a867628e9294a70e6c6514a439dae0f3c550839b14860ccc5298ee103a1294e52e833514a52bee57d8a3b1ade27ca521caa107360de476b90a1079e0a940e8896b14860f4c45c885113a2294c08d8e6c94870eb41d48a429dc318341cd83590bd2193432281e5002e195c0f481e306520c9c0ad87bf252e1d7c3b087e70476251c3cd8593247d2a863e985e9079e3b5c850927d287a49ac1d287450ebe1d8ca16860d0786070c3128ec71dbe54841a2891513a22a8450d4edf802e007c049846309a13b5e572928515ca0f3ca168ac3073e0ac238ec0d509c61c74a234ed38ca619146fb82a90e253a6e0c987d31d352b9657d880d15c92ab627084e915593b3e7258ecb81aa499a763c33914b93b1605680af140d3ab68bb908e89770eac25d4e7d89ea2a1a5c6c33f1719321673e8afa9587064c7564aa186fe37241e988b910a252ec561944f1541231e2f98c8490b3163446342cf859e216275cc37b06fa27fa75bc817101e2bc2759c0ad033539b6736819b13a13ac672f850295eb2bd44098ae49d5f0e64abb4ead8faa0f2c9354a0b8bee282a754c51928013a862c993d0942b2884507881114293a7e22290b29d370ef41ca926a93b73a6c74f8b00939b27544e6880513b529e653c8a6f100a29fa74fc80d15d539ae3d38e6a9d3b1de416e4dbb8afe36ea74dc80910262bc2463c5e5118d3a6674c8e9b21aa111c8664e9b886a10ec8674e999eae3d542178f589d2f005c01290a1289e0312749c9a9016226fa748c5871c153a3e00b802501821c349ef4e8d83221f4c1d0926a9d1719340f2865703d20c9c19683c50f7d3a26305922c9cfb202457a4e6f86b20c9a736c9d1015a286a735c2b520fd39a63778e69252e16c42de927d06ba1b6a734c35906ca49f42da86da9ccb288c96747b78f6e298a5c6c2132581200605880af17191eb63d68f69222a05dc85347ad8f5a3d640b890c48f5b05b40b58f908f2b2004a9b87950f5a3e6a731c01b0022030a72fc60f083e4d6272ec7cb0bb622ba72dc5e1023a1d1c1f6886510c623c447e849f0b56143a128c25122a528c62ec8a309cab33bc3ff4e4f8f6e1ec432c4e4da902005497f4e4b8bfe4f92724c0ad29b64d4a096c3a10bee04b49954e2fa4ee38bc5234e41883e554a71ec60b2b0d298e30887fa833f298c0cf4e3987361faa71bc60b0bd21ffc6779296950f17740918a869b13051c6c44e2f91fa21ba716c73b0e6e196241bc447106d062601a806103122572710c69b0ee619624cac1191329384641e8e829c1f4a949b048f5887213ac47a92c880330264026801899df1a8493e86d1026d00fe01f8eca99b71b44351865899af03d492181a0996b0ff405e84b4841f181c1074c3f8bfe545430f4c338f8a249c3df422f80a24a8c207867d0fdd006600c822e98570064ab84bb18032548a379c0190de52bfe00c941e95f300649924aef803251b2574c019271904f600c813c95bf0064a37473980321ce255dc019295d2ade00c8cb4835300640d44ab18032405a54ac019293529f600c94b081c700640714a7780324da206ec01901b9288e00c9154943f00649f849d980324dfa4dec01926dd26b600c939a931b00649b641278032049a4c1c019211925f600c92e68fdb00643f64137803204da32cc0190cb100b600c802c92c303c498649558a4e4afa2b4c04d0ad122160de947e9083012c204483b9076210461986e31875210637486e519ad20ee66d8c3f0dce33ba41bc18f26222102411c093008e06c23e4c7d70fa619f472f479f904622e22dbc6890b6d1e5e02294148ed318f43df4747823a0672387c73117611ade96881168d1f00549b1467f9b02203c69846518ca219fc8278495208519fe24c849b23b51946909905d092e479a137c1dd0cda010c8ab402791fa23ba00cc027003209bc56f464b8c161fea1f1c5291bd509be1378a9480430f1494b40198042009c56f801922ea0f8a321c61925c90cae1dd832a89df0cf49604021855a008225bc38929710cae19e832a87cf0ee452343e5831a1f341dc8c2a87c726f457440c9877e1ff2010c01907ca13bc1f384cd0c2a00840138adf01922ba2010c01907ca0f9c26684ef0e8a0f8c1f385b1096612dc32886430e220a8c01040c9aade0322277c6510c860abc389802700320f9471b950b23e9081610287590e9a489a102d21f0ea248d2015c43908a63e6a013c797003313bc56f8019039e19fa00cc02b003213bc56f875f0f3d006655b86b70d1e19fc2778adf040a00ac328864300320f8c01386230c42030c15687171c1e498c32580b3015e)))) (q (q (ReplayFast.packedGroup 6 0x4c72289c5130b42145a53fd3a514fe2a9e40a880f1b7129fe9d28a7f1a9d2a865aa93d49537025c5b64a95a5e6263253fc8071aa129f60578ecb27c929e61ef83e1115d29de208925894e716ec4be84d3254a12b439d955094df1bd42e04a6b866e0ce46644a3f80fa460a3f7c5e90fdd28ee6738d8b0ef636ba139c04304e528de2f0896294470efc1ca85f3002d28865108d61102235b2510c80b100a357a50dc6090b15285650a811b02422f0a50acba1023a333a185c6770da6170200bc01706151e7e00b879e932b005c4ca49af802e26ba0f3c01703cd283e00b8a0e8033005c00c49fd802e39924fbc01719b527ce00b8e2c93df005c72749df802e33ba4ecc0171c6d275600b8c2a82fb005c0be46f3802e1bca4e8c0172a81273600b9288937b005c57749b3802e2ba21aac01706a904f600b813c841b005c10649ad802e2b7a39cc0170e7126a600b8aba934b005c55b41a9802e06a24cdc0171561263600b8a949307005c4d940e3802e038a4bec01714ed037600b80dc9257005c5114371802e0dc2415c01713b11fb600b89bc8cb3005c4d64657802e2632093c017024d194e00b89828c9b005c4be4645802e1fb209bc017026d170600b8658805b005c016427384e619b4415425980d64f32100d3ed0fd507962f593d083c714742cc419d8ec645920afc39b0f3500a61bd815e804b0dfc43094ba803f02cc9e98e94802f009400b8029054e007a012c02500534a1400b4025805206741518017802e0aa4012802915ea29ca012c2ab002d007e01489f2802f00a44cd801f03c6005c0e782af02320964580880b15d5005e014801f07ae078c51d83d51336194c3268017004a030410089cd0e86170493581e514422c0457580ad0e3e388a0f2c20103c6266c0f2811904b3204412c45c18052191432982010e22005c01280c103c6266c3268657032604ec9cc89d503ca285408c86e504b3201c5784201855e007a0f2c01f03c6266c0e68a1b15f64c5c4e841e3803e0f5c4cd80290ca6193432280170cae009410081e5158603042e0939925ca27540f189fd0e621c4451b86e50275078e00f83d703ca170497286570c8a194c3268ac32732005c01282010182266c01481e313be26a406a8e031d8a0abc3888e311429078e4ea86530c8a078c49589a501aa389c70182590e621c4409d492b847e423c05688651c06224c06a892b0e6227ba4eaca3f144227544fb80ad01aa380a00fc029003e27ce6428a72803f0ac4014801f12d627ca298c5e50a61007e0d981d90cae1914329864d2732007c52d87170c2a1cc47879357229e4b343b24a5b8e62514a100c19107260792014c0291335063e2f293d0812b080457f4065885e063a007c065012a003a162c2c5241d293632787128b6f11042db496188762582521c4f9255528ce8bf89590add28ae94e93d0944b18340e8487b8742550a376c6710cde1f9a0b2c01500220592333c4990cce07cc43d86ec941f2b7c5e2470f83261c3a0d6c5bd0359281e2fa8cb48e8f17743a343f780820fda3cec4450f3928062f28ea083d307a471042d38eba0b4a107c58d041d13be1dd84ee80d310e403449ff8be6518244fc0011b9d0dc63e9924486ab1f4c44f4349869e0d52125c37104950c161a4830490ab065442a41a98c1e06a24f3d51720f91bce55886f285870db416148c386f6230a145c3490515276e1c5902291370ec444d49c7873e3c624d9c3c514f926be3088e4f0ffd2656308879f872a0efc185462789ee163c720430b9caa4b92128c7d325b9079e466874104a2288a0f2c1e703d21f541df8376838b1f4c91c419d93b629e20afc3ab25ea42ba014c15f0fa600a41cf819d24d60aa4a2241b1815e3b3a0cec3d5033a00a41cf815f03ce078c0d8870304ea4594747419d80520e7c561815f033a0efc0ec419d80520e7c561815f033906b62e184bf0ad900a600b80250052030474683d5002e009401480c5018206aca278017004a00a40608e8d035a0f240af81b1836226520d6c15f03b2005c0128029018a11fc0608e8d032206b40d587d30ca6193456181c503861d0c74285cc8053057c01481e50c4e1d6c08c830b158606c2313c15f03b207960af8e9b07aa067674681d280531f4c3298645005206741ca8e9b07aa49ac2dc91f50e260a9c87d8e2a833b06740f2430b8742076a0f2c15f03b10676014865303ca078c1858e8d14160f0c0ce823b1d2637aa185c15f03b506c675b8a7f101629ba0cec62722c900a60af81e5002e00a404282330362044c559819d012e283c526813301623a341d283d514d6076419d83c3037e0f1c80190291c12381c6de8a5b14660c2c3cf419d82be174c27089c701fa212c4278851117a06744d981db135e26a24d9c15f1d1a0e941ea81d907860f2c4d98a731d8e36f24d9c9b31401271e0af8aa101623a341ea81d914020f2c4d9c80f144906c6119808502be06c45058aa1136603f44e38aa7137e2ab24e3c4e109c62b544dfc2af03b526ce550815f109621444df89c7149a27fc9a989b2937f2a9c4df8a070bae558a4e3c84b10a2057c3ca89a903b6271c4d7ce9b054626944d784c78bfe131a3cac3850d9906c60f481e32835057e2f48a431d1a0e841d28e6d02be428474b944f036237ac8b281cb15ca0f041e2875f21f60a443b187950466) (q (ReplayFast.packedGroup 6 0x3ec2f388e50af228cc515858d1c12064423f875b15ee2c0450d842505e21f5c3ec86590b8224e4339876496031cc44048afc945723942bc8acf1b9e27d23adc47f0bce1c043ad95250fce014492b48e58bf223943068e51156923961e78a2a81f717e407d88df9cf22ad207dca33152626742bc8b0115ce18241e78a3309ce022c74b88df11ca029c42980fb019a33bc2f3847f253238c47409359175a50644fb8e2b1bce4be4409929f03a237ac7494cef8bf22ad2580c5f9156a2b9c5808e790bce28cc40688130b322bf44ea8af6960339e40e588590af23822562d32326b128964708e96916b537407d45f9916a17e451285eb2779289651285e519dd28965808a2514662a3c56285871ca928962fc88b50c1618942f58a2510b228cc5638ec31c1128962fc88b5146628926afc57f15192afe2c38583157d294684291492aed28963058731229e2944312950b0d4e491a2fcc8b5031e17e24d5c583159d17e62fc8a25160228cc1ed83df0396357c72a8e030bb238b474d84dd1d2e2374476849f01620aac4d54a258bf222d41e78a331ac2072c2c38a9d144a17a44048a969ac317e46afca331512072c4e18e9b132117e66b085f91abe26445198a89116a3a6c0f289c29abf357c75c4ec38b0e2a4a75cca331d86181475c858713753b0e2c389e89d730dfc0c585d90f9a0f841ef88e710be52e22fcc8b50bf228cc544899109ba26445198a8907b60f748ed91f72832022c7db45f98bb2358445a89f51c1217e44048af69c0f13744bd4d619596357c4ee8e071466161c54e4d5f8bd633be45a93d08bf317ac0c68a3307b60f841ef83a11bd61de46aa850d1d8623e447385f90c4922d62bc8cef116a357c5698d611b9e27ea6b0cd5f19de35846778d5f14662a7474d89a29d6f0ea44304d5f916a15e45678dcf1abe25ac4fa4ea194f2452a6afcb0114662a3c6af89cf13323a6e26e874e9d2f0f6c1ee808b08ad357e0cc88b50af22b3c6e78d5e9d272b446e789f8916b33bc57e858d0af222d47044e8d89ba2a2245ace8d108e15e451983db07ba3a3c4ce8a9315ee297c04584dd07020e9c19c8457116a0f4a747cdeb22ca19dc37789ef229d3a365808ae69c1338244e94e559caa273a745c60511cd39b620484070022552a732c4072a2e388e33e87e69c07380c4bd4cef9c4633ba72ace07158938de5198a8f152e42845014e2d9c0e26ea46fc08b11bd33be51989f51526267426e874f19dd237e1ed83dd01fa115c46f884c9c471f342bc86051012388c563858d1b9e2b3a711c18d0af22c041ed83e107be1764473885f11f214343bc8ae715ee42846f58a1d1d2a274a580c80d10262c0457b48ef91be23ba580cafd1c46459436e8deb0ef238dc7168b011cca2b1c72a8859159d39961ed83e107be176424e88ef11fa161c2864e5587422adc52f91650dba37ac3bc8e55158e24540148a549cab0f6c1f083df0bb215f4727c49d1c83009c2864e3794662a4a716ca331315388e58089d31c4615e46e78acf0b1a38226e7c60315664b7caab4b0194660f6c6e789f5160217a40e589bb12f6262c045880d13ba271c4d586e701624b6a4c5c4db09c6262a580c81313ea373c58048b5916a22fa6e7cdcf1339388e409880d15fa28cc3058947152e18942f28e2290c30dfc19d88611db10d9e1b3835f13b1388e56485871c45389e1e489d89c47275c7038ac89ac3072c4ee48c38296230a580c1cb13ad28ce5808d611466388c4ad89f887ff0ffc9bc4e238c1a2c047108d6115ed38862f486249b9f138c3a74a25944a1892580cb010af2164c6e78e09958e381e1ed83e11181380e1ed83e1132223062ee811d0e9652ea419c8c11066459c1e94dcf9466357a6b0ca3313ea2c046b0881315ce35b64b58afc9ac320245804d5f93ea33be0e589d299b729e44828548999f23c42524cb58bc60f6c1f0811d190b1d2c6e04c2b91f214325e1d02529712e861ed83e115dd2c0653a81cd146627d257fc1cd039e269a57dc9890c8a268a575c3a113b11d3e1ed83df288e17843a74a33946617a45754ac38c0a0ee4523857f15fd28ce5198af714022b3c5638a3d8c0606341f083df0afe397457d4a3395862bdc3e586070c4a16cc2e7841f2aa604fc51983b90c0a2c02519cac31466216451e8aca9467181c5194a3d9586181c312841f22fe03342d99553027e17ac57b89d31b82217c92581b5076a28f49428afc960306341f083df0b5e21d40dc4aff90de20b45594afb920a2aca4d8c97b27ca26c43a092329467107c9e89285108e16cc5194af5831a0f841ef85af10ea21a40dd80ef03412bc62f185df13812bae56193d095bf0f841ee8ad5829e15244868875215d2b0e2c8857907b60f8456183f5159e180c559890d10ea555c56a8adf15d22bf43228aeb13721774577c11d0a1d2bae3018ab3121a21d41d089d9074a291a574c6031566243443a83e695bf2b542c88593159e15e43018ab3121a21d4aab814714ce1914a7a8aca95ab16442c98ac3159e15e43018ab3121a21d4aab8ad515be2b2453385e315cb073c4e14adf831a0f841ef8e5d0bba29ec0e789d695ab180c559890d10ea063453c8353148d2b0e2c88ac30c062b3a561c9050af22acc5674abb87422ade1e289d895670f841ee81470a912ac63bc85a2955b184c80d45a1871e) (ReplayFast.packedGroup 6 0x13842fc8393120a203c4c44905920a25ea477c8ef0bf1248607d83db07ba384c70d898f1c1924160e4897e91df23bc27086dd100e25ec8b289a091df174430083db07be23bc0538e05093d23be40788dd1372174430083db07c2187c48f83f50a1e044c5058807101e29ea46ec5d10c02237430f85d107b60f841ee891d123e240c1fa85470a1e14343d3811302421de40e489b705f626d246ec5d10c020e4c1ed83e107ba187c48e891f12060fd42a3850f0a1a1e9c08981210ef223722fcc3930bf2277407d89c90ba217ec1c989a707b60f841ee89850f42151c482882d07ea2484287861f024226d44c589d70736531c4e084df11dd262e07d89c9102223be4b589ce8bf303ec2fc8af713162b8c4fd881511dd262e4c580fb13da204440a89f1299e27924c7c45b0b29262e4c58811102a25ac0e48a70931703ec4b58ad71026072453648e9949e207e07d8097132d17e61ed83e10bf217ec2e8881f13f623a428689818ef237aa474c3f5123e187c4748abd153e2bcc40b88ef83922a02474c4e11345207e2e885fb07b60f841ee8deb22ca40643bc86770a1a23e448185490296260c4f145f981f62b8c80c89ec872703ec1f083df031a373c3018147156628f4486882d10ea06e41a988e90ba217644e48a6d15c22aa41c9944f031f04644cb40fb831e03ec40f81cf0bf226044778aff138a2b0c4ee498181f614140c78a33157e357a477c5f9103e07344c088ef13f5260607d85dd031626041ed83e107be1f3447388f915dd23be4c085f9031e2b4c0a388ee930317e40c789810c0a180c56949818bf2207c0e6818f13d618044fd45f9903e073c2fc402787b60f841ef802691df03ec2ee818b103e0f6c1f083dd0a92296c48287cb07ea2c0c558850c91bb278c17d89e088af0f841ef87cd0c02239a07dc0fb11de26044f280fb11de262453385e511ba2a045198a6108ae13742738a650e1e29c222bc0fb146623bc530818f14d2160c4c4808b03262374540860b0faa299c2f283db08ae299423f92ab277a13ec28c8a73253201147ce4981831e03ec4778a690c0623745408a3314c2160c559890d10ea291c1da9285145123be46e818f14660f841ee81cf0bf22b4c54e81cd13f6268c30181470b061524484890d11c221d474b81b721ea137427380cd148a2af4579860929cd17e60e685f913e91e061f083dd1d4117e671e87a10c8a063c51983e10f022b442fc814715b60ed49428a408f03129c0c78a3311de2a344e289930bc6022ca678741159a28bc27380d5116a1e044b1948d14b22a9450680a713061c2c71848ef9c7a1e8430187cb031a0f841ee83df028e1544482890d115e21d42f189b091bb207c0c78a3315262b3c4d58ae9039a27d20c7c8ef130217840c588dd031e16342bc80fb07b60f841ef8991131604744bf850f11f224044348dc1297226841a68e8b15f5260647788dd031e16342bc83db07c2263c4c885dd023a143c48088691b8212dc4d0870d1301262e0e6881e804f176424f80270a1d23be46e899912f5237640f818f0b1a15e4477898b1376270c5518e9711ba0fd44f489f8938726ec4c5881f031e16342bc89c31d2e23744768ae507b60f7c05785e1093d270e40f89c311fe073c4f489d2938726ec4c5818f0af228924ddc98b11de207c0c7858d0af228cc5428a89138626ec54b49c38bb2207c0c7857907b60f841ef8df70b461b743bc8e4e931723bc51989c314062a144c58a8e940713742738aae938728cc0c7858d11de270c40f87451406285c26e8ab9039e42844e08a0913d2409425b4a1791de207c0c7857914660f6c1f083df150a2a5c71b85d91bee168c05886dd0ef239042524a039466063c2c688ef1386207c2bc8a03137732d40e789ba940728cc0c7858d11de270c40f857909ba32d44fcc1cf1381270e7468aa291df063c2c68ac7031e15e44e18cb51386207c0c78579146627a447f890111c221a457b8a932ade3a5c38684b711dd27a62ee818f0af22e824e1c9d31333073c40f48ef942e139c50148dfa60e505c50548db81aa233a45ac3af028a035445a418f831e207e07d8a7488af03ec5198a6107b60f7c0e589b90bc202bc74b88ef093d063e46f860714660f841ef8b01039e063c31288590b9e17a40e684570316236c4bf89a31322268430287cd103e370246dc4dd13d22a5c54e91730c0a0ee41c68af488af381c4dd418f9602237c1ed83e107be063c0e6897b12fe268c0c585e10c0a1f34473885f11d63a5424e89810dba37dc15689a1100a26620c7cb0111be181c0e684891c422b540c789dd0f022c0a0c7c48915aa0f6c1f083df0f9a063c0c580af093e23ac47988e710d2181449f89f8831f1f3451983db07c20f741ef8aff13760634302808b11ce236c22b818f0b0e270a580c8df091228cc32281cf15aa2c044c5899d15ee1e044e94b0194662c0466d94cf1331336e26e94cf151d2c06322848915aa533c5768999139e1e061ed83df0f012bc61ec823a95ab2bc44eb85e11571296e1f083dd19b528aea4c86ca91cb11fc2f3928514b650cc6499299175a502a3adcdeb074235522fccad10b062a5a167c60315a903ee2fc8ab501f623942bc8a33152626743ad8af70e024284a279165143a0de41cd89d3015a295419d811b01160b3c0c3475b8eb603ec4048d6c8eb7))) (q (ReplayFast.packedGroup 6 0x16d42f786db049a18cc30e85fd0c5918ce358800c8c5b001c00685d703160f6c1f083df0c3a1f344738c2b158d1876003800d0bae0f6c1f08abd1596289c28690251d290f761ca89bc804f0034013861d0c7e18f40c780070bae0f6c1ef845d072a26f456380fb2af21b743848707143a0f7455a40fb800e00342eb87790cae03ec52a445d91d22372013c02711d2009c31f863d031e0e5422e89bd0cae18b456340278c7e18f40c788dd072a26f456380272af2195c316c62d14a9009e31f88dd0c7a063c1ca89bd158e18cc00387090e0e287455a80b3023a009a319c6330e9e23760068af710222b9a3a7c633031e00341ca8ae709be1d3c55a4633801a18cc46e48e991d22bda46ec8e911ba2bda474c18f001a201ca678afc91bb18fc31e818f000e0f841ca956f08ba26f43bc865715462a1c525474f8be61c1c93e445d8df655e20c7ca7508ba00340c7880f27422bf22a3c5ef0c9a1f9a22ec00d031e1d141ac8a75102a203c57b8afd08ba0f2c1e28ab513ea297c2ff874f0c3a136456f8a930a8e2b3a3a7c0070e9e26722a3c731229e107c3db8e692a1604da24ec007001a175c0c583e107be1f342fe85ae87bb562c24e41f1800e00342eb83e107ba07c42a3414f801a17ec1f083dd029d18b6006800729fa048c43188fd0c5920fe0598ccf10c9207e23f92ec90070f143d9880281f703ec480886929f91e7e27e93368f031f5494b8e4706b20dc42e686eb8da649f231bc7291cd111ae8b884f70c3211ac25645158802100c4f98393251903ee00383db07c2048c28a400781f6001c56e4551883e11fca4a4535813a00b21ffc1bd09a10fe6309819108fe397c2e68a0709fe25f2128c6131056071a0a7c14f215e4b7c2a8401989ee397c23f83f900324bb2003c9d3000e094435840b9817202f401643118ce219bc43d42518c6e2bdc00386370a6a0ffc2fe87cd07b60f841ef8251156a174c407861d22ca29d436e81c9093a27d418888ea8a6b16045674159890e05621ffc58115ee2bf429a8ace82b317c40ac882b024e0ffa358c585158d18de403863713ea072440a8a748c6f17fc3e585d5031a29e44368811133a06cc07d8e4b03b22bf4a679285147117e6567857b158d001e003800d100e001c00689d30bf22bdc0e489f50c6e55bc31cc80b15cd18de55a818d0bfa1f341f083df0ba6239c48e861f0c6713844ce462d87b60f842e8850e8bf3001c006880f14e9119627b85f108ca1e44a79812f22be45f429b45958f7a19322bac8390aed001e003800c82a7282c2fb93ef10f5001e4e98153000e2bdc57e85f7132a29d440b8e8f15cd14d62f88995031e45946f586ef0c9a1cb43db446b899215da232c5f709ee1e44097858f0a69001e0038ace88af17dc0f3415395fa003440a881115ce533c53a412589fe054c09293fa86230634473418f94ea205c573400793a60034003818f0622115a1c9c39325551176a278ae688af001c0c780fb03b1063e0a3845c800f0034003818f13a6115c22ec1c913e9115e00689d301f60764188ca75102a205c407831120322bf2188caed12d62c0a182c30506210e4e27d897c86a717bc3cf42918c32288a0c7c3dd07c217ec2a4890d10ea06346e781b9215e53d41a98a5b0b9e174c2ea818f13ba26e44e0822f13ad063ea7a818f14ce2b2c5518ac9045f1854511418f83720ed4a7a81b715fa03340c781e714822ae430a929283cf18543cf418f94f6295c5148a65074227fc0f3400d81f62b72003c0fb072617e400389c913da00340c78ae101f607244048a6c831f141405a80fb07b6072440f8a6d149e0eb419d8121031e22e41fa89810a25063e07d8dbd0e1a284205ac3a10bee08bc50580550522103c33c887a801b03ec00389c90bf2141429c800d016a063c2ec85db15522b8407d8997153e04620c7c0fb07b60f8422b88f90a1e048447440b581f60f6c1ee8ec11d6a37642318594801b03ec00389c90bf202d42ec800d0e8a03ec0c740b58a0a14e407d83db016a265c04b8a4f024238ec0d28ebb01e6248205ac6010f9a0f6c1f0845714b623e405a400d800e03ec5548ad7139217e430087cd0a7200344cb80fb07be025c527812108ba459457085db0ef607ea22ec0fb0dba1c044b68ae0801b03ec28283db0019001e2fc85050a7203ec1ed88ef08ca001c006c5971d81001e2fc88ef08ca0e4c282853901f60f7400385951daa15d46f4880f100e202c006808b120900365308a8f150a55bc54b40078bf223bc23288dd0a0a14e4319862d0c6e0f74216846b001a116c22e8ef51016201c3588931127620fc37580071df24a8c49040b582d6143a006c3dd12f63b52003c00d000e03cc05a446b88d63b542348dde88d7116c22f8de888cb174430087cd0a0a14e431c83db07c218cc316863707ba115c3c08a5b11f2143c286812102d6201c40587f30efa253c4a6893d12621bac232897f085a1ac4235845b08be11747e1446b88d63eb42338fae88d711a4235920092ff03ec1ee859512fe480c7d6804b228525fe2ba8fc71f8a4c8c00891428aeb01dcaa5857488cb03ec1ed83dd08ca16548f491d11f3e01dc991446587b618cc31683dd085a1ac44bd91d11f3e11948f2497b81f6165a46ec5f9101e237453a4905920a2622477c5d10bf218041ed83df11de25ec702849c92f7) (q (ReplayFast.packedGroup 6 0x3b49be8a0a929b22443e99503114208f4090820119420f04686493d981e2ff44a68c128f2335d46c3894d19c51aa63c880b5127a16622acc1cb0bd2182431291650dde1bec6f583a121423a24398914f06aa1a9c354876b0d3613449ab93ab279201c45058559282208ea4a6c0b10242228249ec7890cae266ca78932d08424dcc03884cd1416121c4d9471d8676046ca31434b9b3a24f40e88d41001e07bc1a5893d0e3a11fc30485e90fa6064c2e689d5130a032c4a389c70ee21cec4f9915d0a061f145508bad002a4d2a49ecd410696003c0f7871d08fe18240c885e90fa637ac4a3916525f2148438386f50b82166449dc4212ad91bce925837b0de50d2e6ce8d41069620344a6471d901a36921a5c34b1b391bce45b833b07a50d2e6b98d41069620345b48d410de62f7c656871d182d1bce00781ef0bd22f7c6d28cad105e271c632434b9a82203400781ef1a822da46d2860920321bcc1d08ab7182e32b406a8d15127a24ec182887124961e8444e88b706961fea4d3c01d085526961388a0a83df07bc6cb46339122531492f41ef8c6607bc007944f06be0de41ac85f30e021f9c54f870d16d2496c9d08939014e01449a589110c2e0a944d3880f17c2306465785d7134a54e24d3cbb7180e32342eb81a1134b4f3c725491188fe4be44d241ef8c66076c0078b691a82203c0f7894d0bee2a444c541ef801e40646d241ed83da07bc48849a3a50a32324d0c1210305267605886e704c126663b8810d0a05265e38486f70b81264e80c81d88c672da408c89930c66205c4078da0932707640ed9019001d06c627081b0932326446704639875a18e228ac7d50c32290c28a49918ef63612488c8251221263e1e493a0931732b46328c17098e35ca4c4d4c3295526064c080b1015e2e0a4c0cc57015a2f2a4bfc811023122a6060894e8c970c140da87a110e2492c325889d116e0d2e38d834a860b0eac19c8145036a21c4437924b113a22a445b8304801f003c6d1494da50a3692455c33b19c114361fd893885671f5c962400f801e0acc94288aa87030eb41d58c18801f0acc12583810a19001e003800e84df001c137481b800e206a488c00712212076003881c904b001c4124381879e0e040cc81d112d622ae4048da4870322ac5b486f30702202460b8da527420f1449d924d127924ee19c8d14915720244b581cb17c1143628682b28de70eac1d48bf48a1b204c6ce43df814e38c2159c6f31a821434153824b0a1a07345b48bdf071a062c3e582ad299e305c6328cad211e0ed406a823f10be22ac92582b307be0eec1a0918092431464955450d9276143236dc08b1505143636d824b12422da45ef81cd0bce0e342538e3d0a1a305c4a68983175a0fec0538939127e1b743858865112632b48b48c64929b4ac44bf80a7127e217c925893d995a253468a450d8496129c4908b6917be073473c86090bce166460b850d13062eb420089390e1624f2286c4a71c7a4ac44bf80a7127e217c925850d19562534689450d995a34542868d5892ff38c4154927092f7022ca43494f9c62450c94c493d9396553c56249219242092c5ef82a71ae62da4a55885f24960734a67894f182e0ab449e494fa956219444988ef19590f7e1ef8d17195e25361d890ba927b30a46b78c669243248449dd2850db524865b48bdf049635cc0e68d9d2956219447880af0bc6138c4828cad182e169c53e49058dc652723f0c5db0ef61f8235ece310d7a4a62477c23f13b523ae05784dd0b0e396a474c08b172d23761d88145116b0474aba477790ca213c3a7c08b29d91bce12581cf1a811b6e6ce88051b4903dea2a84c501ed1af664991428d634254a3f8f9c8bf319bc515450d8116139c45a43dd81aa03e4424884b249623b45f493e4849714346cc83dd16d217e408c8d3d101225ac6cd40a5878639dc12589ad0b920dcc0524639875232ba286c6b107ba17e4286896b0c711ac62fc83dd1a861ac440b8d9e849726b4125848701491ac66a1880f12d6369a1a5c34b0511191e1d4823f204236f231cc811102a34fa319cd45101634fa316d2d5186518764038da486570cac6d345f987ba0762286c807102a351224ed3cf0eed0f7624e8b6907ba046224ec3dd08bb368c4088d9c87c3051461f43dd87ba533c6d243df9ade51d464143dd8656365a1edc1451a290cae4038da280ff0cac03f84ee86af0e7c4ec41f18dd2007a0c7c35725d1059e54c8703295a1e244cd86f30d7a1d9207dc4c909590326308835906be4a5c9cb89ae804f184427b85ef0fa61f9c93e878d06b20d7c4d7938f252d003633e8406800f001c00685d707be0f840138afd0bfa062c3e688e711f21274434818f08ba1874ab78ab507b63a5450e8a2d153217bc3bc8ac70d621432013c0c9004e1cc45734027831e0efc064845d004e00340f889f50bfe27cc324864f07ba26bc56385f9159e03ec56f8bd714be24ac0b341f1831e0efc064845d004e003430c8291130a0d4c55a87a10c66137c0f8824d159d07c600685fb03e1093639b89ae829f1e848a840c9804e063c126862d0c3a0efc32180c9135e27f43d089f5159e053c52f462d831e533c0c7845d2ade001c57e8ab5093a21a474a82ad143909360c7824d22ea187657e863900190936323864f08ba063c006956f0fda39a4abc91f50ef2) (ReplayFast.packedGroup 6 0x564a264a9d951a27c22cac5f70fa613dc0938a790aea16540a94a8da03242e24a6ce951db230c2175c0b305d51fa61cd878f0fd118ce08e8cc682b329a44f58633189a2a74058861b151a17f45518c8f098e30240ed81930ba6183c6f585f722ca19dc36e86ef154a34a420f81590c3e247c54b88ed1336128c23d92f882b30e840c985792a12292c0ac894c954b162449188e895471fc4550c61b14fd2a3653489eb0c66313454e861b15422a346a849238ba6212c42788ed1246128c2d3861e9543186c53f8c8f12d6131c6044a9d93d627fc33f4a97923e4c54491463394d2186c54b8c8714fe203c33f8d25197a31e405883391b7a372445c863317d92a5e4ff89eb93d627b44f8861b15192a4e40b880f1b6d2a3e30d89ed151b264c0ed4a89928a50524d9c9b31415080e1018053009e282a4a2c04512892a163078a4b1e352a0e9a389f694132e2c504935c8f77313c0d0446b82b61eec23549a58d3a15b20f7c70d07aa45940f789a49503012c2074a7b96de202c5bb4a798fb2535251ccceb0a6d289620f8e8314490c4618886ca944b107c307942914724a945124a7596e6137c5b048d1a73a2342533c7d322ca17dc5334a7387fa11ca538cc231016309a536ccbd100e32ea534c2a90361299e100899694cb1b142e04a618da21a643ae874294bf022c52dcd63102235a24d7c5851ae111d63ff89af0ac211d2126c3bf04992966057904094af17542e98d7e94ab22ac40385851b210fa6a958db71afa2f9c1f48d8e949f32ec4088cb8949b36444088d8e94971f4c2f7906a948b174c2e88d7087d317f41f44a418bae0baa51ec64124d915ce3078ba50f7615ca299c4f70a6628f404945338096011c2994a3d80e601dc80d4a39883e45fa162c1550589288630d8a211aca201c6b34a33884a1a64a4a4a2f8df24892514c63d1cf5285e2e38a16813b02742674a279cc64c1a435c5ff10d6392a512d3970e8528769e48c930271285e2e28df306ed28465a68a0d902a2dd2501c63713de17043968a628363280c0d8870322ca42e2091cc7f194a048c5cc4a09870e0e145de4a038c3629fc0d889ff92d620a24b4c2b5023625a24fdcccd100e332a4fcc45508923e721f0c58507c106c60d88b4d13eb205c5b741b183621c344f6c9f5102e20546da41b18c3606c44f689f113ea17bc4e381d893db06c440b880f102a36dc6da839f873e17bc01387eb0dee19341cec73b0f6d06c64f589ed13e227d494294ad13d20e746988c8f177606c460449f59a9620446a749ed905227ac4da90b913da27c66a8880b1a9527b6423901913760d1438c89b7238d0e761ce8deb22ca1edc37b865693d720a440a880f102e186c0ed8db5203236da361c6c313a127a606589850f6227ca4f3c5b3215927964cd84250b15278e9b292f093c3101c33e89e68dd720ac90743718dd60dc2384c39f0b6613f43f5870924f9277669880af1775276e08d8cc493af012c96349b193622d924e9c4bf05e1273e0ca93b2939311fc2668bad13e527165838b0d02362cf24e1c47708e219cc20743f98bea0fe24e0d2a50aed1e7e82c8fc101da42721cec5f7073a26a439d887b132e277c3cf49bb937629ac67d488b911630521f8c4e907e126ee53589ba82bb05740aa802c93770cec66049b98672348a4dbccc91a9e1dec69c49b589d2138469749b196ea1dec59f470b857e0cc237cc70b0df217024d6c7bd0f6a399a080c6630201147e25a851f097126ae977879d1c2a473a4c5c3ad076e32024a6d34f155a1a9c4de4945808e282a49ec0130272282a384c7090f3522ae2c28d92914335fc6b483ed1b21222e3bd8bfe906b2dd44088b6e903730944088c228f232ddc392c80716e91aa66138807184918e65ae84df16dd15662ac8b7910222dca2acc80710162dc2284c2a901a107863208a4c802f005c06882a703c11296495850886970074008813883c303440e78d97001e034400b85f7145a0784ab7898b16d1079e0f382e8802f03440e78b69002e0efc1748118802f03440e7800f0bee005c6cb82e99b3a202c6d241078046041c87f4211816222820f7c5f703220e543e991f51bd619dc37b82671cfe0804174879a802f0e5430a801683c30724068c00f03de17a41a590a101a21c0454f87e71042182492d891102832b6449c40d181a207440f7834b001e050485080d11a8208441528d73115618e40f08dc917bd08460f7834b01a22da400790a11a82064c30485e90c4a26043e9839b122a1fac93e85990f1e1e2436e87ed1336108499684cd01ca070c07480df051a11ec57c809129e20fac6b98c650422176425288f310d2225ca23925f17290e0682b90410a163fd2108cbd5003e32820f0cc57170630dc61485e11d6d05061a5865501a335040f7834b001e42846f591650df61bbc30485e90c4a1aa445585590af2072c36e83a103221d143e98b690f2228044de85210a521cbc2438a0b014e53ec0629307005e1a0c1c08c6506fa36f445b88b9117a492c448884f0152497ca8181e1048624f44a6945529ea51d406680d102821344412881b0d3a020c4458945106a084439291a51f1616fc8d0494d981e23a4605493d9aea23a46ad47919bd6459437d879b11560e043bc86dd074206446328dbd116e22e445d924b10b61e4449e8d6f28aa51d4670894d014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161459449a1866e2682520cc79101e31324f8c61b18e62aca4bbc2a3004d25a663c880b18e1257e54e8aa2928731e44038c7692470ce4602491986762ffa467c5f722ca18ec0d6449f9d2a31c2232c61b13e24e2440b8db687d3309c4078c08849b11945df415990162f9a013c24d19360fa43088027049a174c24f899506a617dc5418a6902b220044678b9912ee3292467c4df09c22cca24fc02707d20934a678a4e87d3093454182739972202c65e424d849a173c0138273072a49f43f58677148a29a41f48191150629e438943e98ba6175c5e7427394ae093601383e914d22ad41398b5d08ea26542fb8c5b047e24645e792fb1382218c36e88a3049a55e43f4877912d2336223ad4cf155d09ce0138a69156a211c30892e51572250c1a989950bee031c52094cf04e6257c1df8159049a1cdc05884e10c221ffc5f38b7d0dce2a944918bc7119e03f420f80cd010a12b4363856108ea4172139c0b1047e20bc74a83891382219436e88932af2096c3bc8e9510a2247c43188a310ca23c442780b109c20564474861f12ee169c687849f12d209ca520c9950bee18441a98a690b0b16146308b89145f13840578977823a29043a385a70b4a219443188f111fa28ba4a1c027156a2ae44238a69157a131ca67881b1286297c0e48a690e2a02c427080c720a61b9c4bb4a5f816208fc2708e9507122194427889301fa096c126808514be07ac3638af0957b533c5544ab9957226542fb8abd299e2c4c4178b6e945f128c5178510957b29a45944ab9a99e20d255ac3e91b022ae401383e9150629a463c8abd098e2ad45f64abd905e36da55cca8314f52ad60e48c26956731ec4bf8c7495631e442638c78945f1b745174aaf9afe20446be4aad9d2a02cca6d4aa998ee20446384aa39b6e20446dc43e990160fa45418d7c90cf062c43392fa87d3009c5418a69153a0e5455181c910161fc453d83f118e22f9c1f4823f0bde48ec4e04aa3950629a440587f114f631c42638c22953b202c4038db492bf1384263858510d50ede1db87cd12bd2a0e157802694c702c40578b889487027c91e919a945f1de4abc49199b02211c68345858b0a3182162c15b058a26320a9c7d31486121c2f7819114f21094213864d02a524165888e95164d200640080af01622dfa400cb21160906c64008b1701662cb20acc585194a2f6c630882f1b1d009e013815903621272384c47f145d18e627b87088b1f065461043f187e218e200cc58f0031177e2ef890480db01b448c40278912009a52ed18d1505290e0c88c98849b09348ba4969870a25a228ac1930a2916861dd85a094631f5c52149d587662752512c9ed268525fe3a2897e8a1329a4284445f88be50621e0c3c117190fde33483f6807f198401f4279866a09e2508c6611d3d246634b8918940716049e249d5829639aa4e0c3891c9126d63018df88e471a3439148e38bde27521aac3a106a916563e981931932121c307815b16aa03942ca41b1804e186c47181b10cfd238e0138159031f205c6be4027804e137c26c81590c36203c40a818f1ad635a46b181b192d606c20c7c8e302b2205401384e10c3627d44da8cbb184a29fca358731229e063c69149b5804e056427088e313ea186c0d8944a91c7056401384e113ea25aca2548bfa85228943508a5c91570ea41d683ab17f1162605182528aef0ea41d68b38893b20546bf43e187520eb464f415982b2009c69884e114210c164f6861b03ab25ac53f41bb8c1e27020acc1590cfe009c0ac84e1289506b61cd86570fd505660d681d502b106b64b58159804e26d45a584df1a61009e01381ad102a32ec0d6880f004e32f40d68817004e056430d81b1197106b6647802782b2186c0d6802714fe009c40a8c25108e0ea440a89ed1afe348c2e98145187e16246b48731229e063ea1487a1019a0c12013c817101e009c61385ff0752203c33f85d3031e2454679833b06f60f4c45b88bf2496238c0dc861f027e189caa6418f8ba6203c2ff83a91b2622ac61f861f027e247448f924b10a223b41fa81bb297603345f685f7074237ac8b2849d0ef21b745188d6a81930cec1bd83d2804f15dc1d483e109ee17bc0138915031e18dc37d80c9140619244de418f8bfe211c3088d7d1a4233b42e98145031e30fc3d085790b1215b420f8d6287c3186c2bb8847075229140d88d2107c2363a2bbc61b0362308a0d6c1ad2a1a056430d8c0914fe27b41da884719f6051461f85892a1234a4398841f0c4e50dc26841ad82b22a740d6861b0cfe27c473885f715223134263944c893b183c20f9429254a277c2bb44659d2a31420d6cd31153a0ed42e9849d032217dc6f591650cee11942e98847076a17fc67d8cc9028a063c5428c3f0f4215e40d68a6288cb211c23295091545127642385ff1552542467d8bbb122a4ba424e8cc89553174c42383b5154730fc0a28cfa953b05646044153824e054a546c78f0f12266c0d441d58c3606c639886370c22298ca0987b706b20d540ea41598c36056453f896b13d905660d8880f151a184c0c9861b0cfe29a4a268c7902b202c40ad8b5503b6033406f80e522ca03e42ca86dd1156248a440c81719710bae2e982ea83631f4c309819303622a3485c83a122ca37ac33b8a9d0dde2a8c1e1815b16aa037c072919b0b2a0acc4404aa38c36) (ReplayFast.packedGroup 6 0x406451243f1804e00240b388171b3a205c2e98c2307e226d2149c00902ce205c2e9829309b216042fd8817079e186c5128be7122a363ca5d8851123e0fc430f44d98b0217ec5f38ced05d70fc44854293804e00240b388171b39059e00483cf0c360bac0b3899302ce0a4c004416785d6059c8b286dd0bee2a4426f8009101e0f3c013861b1b4a29042c084d90daa17ec40785d30c3e247448f8903112223b492f84a3197a11ec2d58617178a1cd4074813f157e135a26cc0b12899059e26f82eb0012203c1e785d3004e186c5f68da50bf616043fe84d91ad6059c52080b31d2a218c428885b1172215467989151b26165c08e829d1c7e3874026956490ab0cec1268585027e2f1465e416795222a640b385ef0ef233cc73e8d928ffb187c485891f19e6214448a94bb1b25137e004880f079e174c013861b09be1b56270944c89bf36944da8c2685d70bac4b580270012205426f84e1141916161be83a907a5137e2e98da3136a3092175caa700110a4e4b58ac6849b0cec6bb400980120924149824d05d64064232424d8526002401382eb0b0a1b5440584df049a2eec26f85d3134617ec2c0861f123a247c42883f5129a3a5455c8915188d09362e9893d26ce55ec12646d58b0a0a4c00485d3004e2ee469f8c4b0bf6160474a8851123e187c2708b4a8b0b0bac14982490012009c2c284df1776174c23289c70bde34d46a085fb0c3e247448f885107ea2ae469c4585852600246a542eb852600244f642938492072417584df004e092414986d50552031c30c83530c36537c2cb85851406413a245c90324c10bae013824905261b5400482a9018e18641a9861b1ce6165c1758b1309c22e1c82742eb8c36165c73987fd0bf60bac270858507122a92175c5fb0ba62d8c593890501660bac42f88631c3a122a3fec5d316d228bc6c146d5804e002449e82a90ba60ba44b481590bf63a54428891f0c3e138453d429d90be122c431415982b22fb2149c249039200242e980270526137c40882a9001e17ec2c0861f123e21445548e9517d50a4e00480270552003c2fd85810ba62aa45f38e9510a2247c54b861e849321544928a7508ae30240048855124a29d422b91651bd619dc36e83a10bee06443ea85d3004e17fc12487130daa1b4c3688a6709be35042c081470c3e30fc48e891f074a0ed4925890311da1ff41bb8ee90f4203342a585ab0946029c5058293063a0a746474a678faa34fc2c081470c2a4fd43fd85cd074a1e842798ada849321544928a7508ae174c0138ab309be459437b8deb0cee0e840c894d91a82051c61f83a5076a0ec46478cfb049227f439e8a669567002442a892514ea115c6a54a7580122154492881b152e009c53a80169347312441789a2954b174c30f891f10a22a94a5c8e95156324546304aa58ba6187c48f885112163a5461d4a75828e16042e98a75187d2a5e270883494eb0ed44d0d285149d215600488551342119454b84e114e92a5e0138017127a557c2e9861f123a492c5388a47076a0a8c13949a1801221540138017127a174c1f88a71028e0ee461f4855801229c40138009127a2154013895f09be0ba44d08db6948b046c7eb49a187ce21b41dc85d317ce2accab98d8f122a33b249ec58105d12156aaf82e914e2174c0a3861f187e247c1a383b910a22fb43668a7a801300244b5861b10aa076242bc4e110d52156a678008856727f43968855137a1fb41598e75127a094a30ec14b0f4e4982245c8fd0316122a1f4c8571341002600480270c3a29141f481c926ce2904a6c91650df61b746f585f70322174c30d8ab1289a1384058861f123e23b4251847b0c2e4be43f6899b154a2a5c2108d2a95632904a6c91650dba37ac2fb81910fa6174c30d85fd289a1384058861f123e224447684a308f6185c2e692f9156224544d9c50300460074aa389b2956302c46648383054a45a464743e9948a0fa46a88027002e16042e98c2716ee138443582a719790fa601385d3055e0fa4a6c8d41028e0ee45588c3e948b009c0048a451b4a17ec2c085d318f22fb45bb8e9509c255ea522c0270012174c2fe8a450b020abca8d8851123e187c558c4e1169929161578d40940702c4920461d8c36250c53f848d0b0218742fd81c9140528d65f5880717d9280e2e98a3514062fb251ac5d3100e2fac501ce9510a2247c522861e8c3b186c53f848d0d52280c558861c9407051c2c085d307722b2a30ec2a714d9123630e832a83f71dec51a4009804e14245668a910bde537c54c87790e0645941568009177e34ec27a811d150e280c66684d902ce34aa004c5fb0ba61f345dd8d39031604740fd8a0324ee12340048900959b186c1568a7e9597291461f4ac9867e5282252c637094a1bec93e4ac7879e39c2562c62d013e094c94a84ac9587052c0a38b18919f37ac3c7916503220e3c49386d5119e1d7c4fe4abf8822152255cc18b09ea52e43a3811d15712af6350862c92cf0afc19f81f905ee259c76840bb879e42e2052c0bb0be202940de80e501be25f409390669573143c1a69434956b04845014ab387ea21442c085d309ea04743a3937b092312442874aa3aa5e33ea54ec75f22c9009e4bb8026831f063c6984a83a50a360252fc80b1af9295e48a8d70948b13843c84027948a009c9428464948b0a9401345858ba6)) (q (ReplayFast.packedGroup 6 0x55bc0eb85d50ba236420ebc5ff27ca21c444e8a6903ad15462c5852d084a196492d41d781aa009c1da894314aa4d440eb871b0aa215c22acc61114d2009c1da85ff0e4a15649f280d513e221c411f889d05121c6c2a88a210db7139436d4725804e186c0e985f50c220ed42ff824b14f647d46f593e501aa1bd432b8871113a4d4438d847f084a5252308c0270c22288c53483b50bfe20d455491cd27ca035411f87e286cb063c04f8365004e55bc04f94cf0d510d9640d80270be62654538418f831e00241b2818f1ae50d96013818f86ca063c392881528ca368a392cd4106cb063ca32861b14fe1cc48a793a1073a1ec41b2865928be1d9436289ee8dbf19643b241d789ca21aa04cc0990059063e05d809f031e367440b8d40831f186c0eb86df14d231c461184650c3628942fb91650e4a063c4fa47258c3628948b285f714d231c42328b4b031f131c0c786f5073a06b236fc61b144a245440b8c091a7217445a684e92a1221aa0b9c173294102ee05d8c7e89b355bc26c40bb813e02ec36f84d92ade533c53646df879e1b7c1248c9a8dbf293c1178272817702ec4408c8e81770d4ca328c8f102a32ea04fc09f0dbe02ec13987250012326a392c6191446293a36fc96b013e02ec1f8956f14d902ee04f80bb191d145e32494f8857b2044678409f813e2cfc28b82bd0c32027c05d861b05d625ac6648a2319e225fc67645178176027c0e48cc8857b027c15e848b99e6202c67642bd813e02ec15d81ff19910aee679880719e109be38683f083ff55bc1f8419f891652e204fc72505521c941a1819f01961cdc4c2872512d607241c78619013e247c4bb8a23106a067c392896b071e261406587370392027c48f897703261f5413289e9151e1864511951d0e362aa40ff8beb26a6219442780ad1b6a13a44b1874f019a397c52d41ff955208fc526951d0c361f2c4bf838b17ce348451a89c1015a04741d7885f10ca218c3ee86df10ce226444988fd057a0aec9a8828504b6145c06780d3040e09ba04fc0cb0e6e0e3c3ea8193057e16844c19345013e094c0ff84ad00260be43c992f0951f15e4a87841f07f61b1c2374a35a6a63704630491f8d420f2c0c98ac48e4b067c4b58a8e833f067c392838f07e2247ca2781c902b1247e0e48a348e4b2b2c550461f92fa53922fecad10b1512063d38b46877b1724240432b8736513c53d424b87361c34a278968833f0fc4125880b033e0e6c38690b5289e31c436e8aaf14f5067e12587250496257c40385fd0bae066430d8a7f071e11fc156894315660e2411f80ad155e217c4328851077a1b744818893123e0cac12d858103d6187c2728571244a364427a861d1a460cf40cf424b84960e6c38690b5289e1b7453d86c3955e25a2125c7910c362b34284824b12be250c1ded35310ca213c05681930c3629fc1de838f15be13942b88e5f0aa2107c066872b0e5e027c36180f495bf4d4c432884f015a175c4b180fd019a022c72f857095bb0dbc17c4acd88fe175c2fd8581159a250c11f93531382218c42888fd123e187c27286dd0ae248946dc85d70fba52cc6c94acd959a257a313c6dd1381006600c86268d874b5404286c313352b5e2bd8cdc95ab203c6794ad3823a329a568c72f08fe28c44cd84018cb21004a774ab987362ae2567c81317cd2b2e232839b289e0c12563c81519e10c16175901907e102ee18283cf017640642328abf953e0fc255cd4c7289e1192559cc7726a62faa182c3cf06092abe11f89c0955b203c40a8cf48e671ccc53f48618bc62182553c47f0bda4b0c99f928a950f27e45434aa580f6134254bc35b275127e654b89f909392a5e221844f08a23e82549cfb92a3210f47d54a87aace3eda53ac055081505860408160947305ac87049ed9d0a28e2483c10526351fde30e89070fed04ce0088132929727b4431481d896e04742ee948a8c3b180430e4783903a252c3c14a678d361d9252fc35b1cdd29161c48aac87d327540a5857f07d1067e2ee82bf202a0be40898779033d15962e6856526b128be8b79350941b388c49c492b8dea1c1c4954a038afe56222d4c48704a10c3e45b85a9061d27f619d92650191080e1d085f722da080a4f6c8fd0a2526d695889cc91631f3427a88b10fed25be4b78b1a935f45f429287e693471a641884993873627624a6ca3f09a524f69e793e4923b1dec543490592562d6242ac7890fd91ff63f6927c8cf717a40d646439ade51a447744df8fd649f433b87130da25412252c10f0a0512768ee921108963ee223ac009155e0d4e17583f10c3613644c983528567459437d94590bee18dc1d081910faa0f1426f84a505650d4e00484d906a50bae00482eb031e11d44b583f088eb0bac7384353893a34c2175c009179e009c00483f108ea136449282eb130a190c3508193072a0efc3ea92b128b61f143b587732af20ddc133871285d718641a9867b1ae626bc66c85fb05d511d6004847507e11fa619b8a451db11ee60a581471805137e31b81ad0c7a137a36cd54729f6058233dc7d50736328c321833d130a1b643dc892b0cae1fa433d93408dab19fc5d18121179119fe08d811d19a5137e39689fc89b3533c1f8c0091b020fc40048a5e8917122c42f43f180120abc33f42938dba45a20b3c0271ae6002630d8009079e059c549829307e2) (q (ReplayFast.packedGroup 6 0x34c00c8615001202ec18280a90c2a027c004c009019e02a4600880f17f502ee05480cf0c2a02ea004c00901a7033c4f540098032002405480cf15aa332205dc0190ba1002606780a901a618dc0048a6915222a64381870d01a216c42e785ef245a02ec0fe81ed0152081c56b885683fb034c0048a910b621c0c54c863703fa07b632b872d14ce1fea004d285001202a405d81ed1c9621b442880d303fe131c9a98207153e2e9a103c0a919b107b600481fc81a7033c05480190b41033e00c81ed040e033c0548bff01a6122a103c0cf0152122c94281fd03da02a405d82070e1a142466c84e10ba61604435420783fa02a405d8e4b10da2144067848b03da07fc9a98457174d07fe0548c3c83fb02a459f41ed819e02a415e40cfa99e07fc00c94cf057602a606782070c3602a422e4159867620ca054c2a3040e033c4af83f1072a29ec139828502b202a40e48a708153081c067895f072a29ec1f8828502b206443868969047e0e0c2f987eb216a1c1c36e82cd0366063472580d5076a07f443688711122213c44e825d04c202a414181dd014e1a4450582d1076e0f943908597056e0ae41dd8341069207b419e805b26910b4610380cf14f6257c3bc85f3059a36dc19e84e912f60ba46b58ab5103e364a142c207019e42d438686dd0d85081e14280cf157e081a137cb811889081e06783f1040e186ca1381d2840f081c067826f050b033c30d82af14fd096e19a8610840f0abc0678207197a203c6474207819e0abc30d8a7f157e033c1578a41040e096c2eb92fb10be492c72583f10c3629fca2788c70be60a141af880f1812185c148c2d112210a1630d8a7f289e0d7c2f988c705a2244430b8c2684b72eec4078bec845f553c9834207819e0fc4103861b153e55bc0ed4207819e1e420fece4b01aa0ed451741b781f213140db4103847e219a067c615019e186c51281032032076a081c61b03b2033e31380cf01a70a4418240cfa50a189c0e48615045e20d4065871b149e0d4c0fe80cf155215ec28440cf875e0ad41c2818b26a602b411f885f10ca2d0c44c88930b5a1f3c3e89351050a096c06680cf01a6077c10384ad03da04fc08143538c4e072430a822f106a261406586a1108e1ecc00784750b0217ec48584e514b60d4c0e087090dba2abc5544353906a160411785fb121613a4166800b06a5189e31384571249189e154861510362aa44d088351c9603541da8871113a523c9a84615a99e27fa308c37b29c517fe3e687cb1b71165e692880b1a410d4e29c861b0b2e0d4c1668719149a046c874877b1b690af615e8cec8af707f411785d70b0215ea2f6c7870fd917562de863289df13bc6a845d1955a27ea2dec11b02422ed22d0cac7199115ee0a587e88aeb13d448e41fb87ea07ea128c25117d915c64c58c91075e33fa2b2c3b1075633ea2acc5ef135d13be29c8aa286e316f41b8438f8c2e0e3a26cc4e314f913562ee94b2891b15e44fc41fb8bb607ea162c3c305891196a87947688bb1194509430987560c22004c2cd00110f1e307857486e316d41b843bd8c2a2722083c195020d0e4e3c087fa871f064c1c942018fae08021b2cd3907da34a21a9c57b1b1d0cf623f8a8486130ee41da8c9085f302cc59142f79d0a297495242f39fea0b6c82b42eba56a490204fd427013d0a3e0d88b6084a31e9c5d7418f831e3652127c5f722ca1bbc0d6424b8a3212a2124c2f32579006600c861b03b20b341518008845f2f9c4088bea83fb34844088d2283df0e24a6d956283af00d40fa41c188fe48920c7c00105f1059e21d9200829f04744a5402783fa51ea00cc01906a60b3400480190c36519415387328033006429c82cd0012059c1c7802712be1f4c48a83f10be61fac0a78bc4804f0f1c0c980cb130a0a3c01341678c36289455c8304829f11fc06e41258d821b1c2e040dd83260702013c73d0c59006600c80dd04920b3400480dd284e009a06ec16700320374007829105d1037606e82cd00124a144af40dd859a002407485f30fa6184c1668009078e064c560847f0ac9006616680090c36034401381db078e04949ed80dd049e0942004c019031e14e405d809f00120ed40a781d7061211d40a385810a7207bc3d08d8915b613cc157861b149a17b4a18832a83df0cf415f838f09de01fc17b41d789b207bc1f885f3071e42d437a81ad0fd61c3448a87d307760afc30d81d7286208542d083bd12ca09a412989751416006c9bb41ef922a08bc17581ef119d053e00c80bb013e063c125814f06130abc4af414fa99e11d429c8009029e17b41df87d508ea186ca18861508fe45d439d8737136a1ffa0a7c3bf076a29340a78d888497027c00c853902c602ec0c78009076a291c438889d028e160430d89150b2e13641b283f10f86092c89d8a7b047e0ed406a935105061fcc1ec8d250612445a1b2c22f08ae0baa004c0090d52533c40d4009801255bc1178a7080130024608432b8faa185426a42f784320bda0f3c73109a1063e04f88288033063c00c81e704931364a67848c83cf027c0c781e709120f3c12441e7831e006422e8d730be6079a0ebc38f04960cac85a823f0c4e056200cc365031e02ec04f8559004e55bc05d83b50bfe533c0eb80190f2215c406a86da83af009ca67956f03ae1e422a8c47f0c1e15420ebc027299e) (ReplayFast.packedGroup 6 0x64c1328a3115a2162c2128401075d011e36680af008d219e0f689bf01751f2e3e687cb09c9215e4028b6e86cb2d3469889dd06ca137482048358e0e29ba419c96b017520a66d188591b21207e4098d7e8daf1b5c25c481b903210e47e14819902a059c22784371f5d059e229845102cd205e3ea82b6902b2a4ca8c8455087e47e2276c43b09d920464068bec8f9f0f5c6b1406d80da21da3cec35928ad00ae3e789ab0f3a00aa211c42708461662407c55d08b6514231ad10105fe19e431a480b9eaa3d642228f5a900f46c48e2849720711036206816e90030bc4a8847ef8f72051460747eda39240f424b91b48fc319f43f747d19846204c61247cf93561f3c223842f1f5d1f3e7d0843b23a51c761bf871c8eef33b40908bd88e230e5c4b346d18bd238e235ecaa309de35122d6c8131ad112965d594bb1a010f5e4068d6a87ab203465e435f8afe0d7a1c5c3b92ae50c3e30283b9293e06e213cc14504b60c3c13c435f867604845244321876a3622169c2bb054e1c8215cc2b9039216b20d1c389034609820e0c0fd2486066a0a7c4e3270d033e15182af0032033a023d24311d100661518019039a2fda00cc35f008e1f8415482af0546006416981c1039e053a0e0c1cf0bce06cc304847f064238c40a088211272553c296925900a24d1c8c686a301820ebc01185cd038210ac957940a838307047584321997e0ee459b87cf08fe18245cd8605036621cc0c7852d019a5154712886d09ce214464b8d2725da329a169c2a3008e00640d9835f0fc20aa415787d5094e0efc25581cf0c161a845cd814f0bce1cdc73c838b29921c441eb86dd05a62eb44e5954f04d2496420c855d15e2003c215929106424cd40a38a011dba2b4c719438b8bce0aa41518e7907ae12920a7c7cf166e327438a80c709c62aaa00cc1b306be0aa415782a3072a168c3228df70bd2182400c814f09be1914151801916721f8415782a906be06cc2d18df7029e327c27180cd039e28dc5ce414f96721de473c818f039e15e44e58b9d25320fac2928ca9029e349a00ccdf70c8a168c0d9835f05520abc15180191cf2073c59a818f019a272c94c85251732515443688511a4e32920c7c47f0c12063a00cc2a91bee168c33b82af0e2618242f483950fa60a8c26f84850c9e18240d993c91ef2189403e80190b9a1484178850286bf0aa41518c2c831f496452e84d2808f0aa41518047185905062f381411c61011e0e782a3166a0a8c15782a90fc2073437287db07b2011c35e800b031e0d7c007859107150d7e3e880ad0bc6423c0f7835f10be0d44982418f9cf21c54063818f1ff640e40bd905c808f0a8c15782a90fc220140e683d907aa0f5c02386bd94020e2e5cc8c95015a1ddc84740478c121f6c02387151cf21af438a847f0fc614b436894cd269a535c17e87d528ce041c09a40478dca04ec02380c71396553c2f38e791d02496449c845b2646014492b910515ba274a023ce31008e063e40087ec808f1b944038b99207204ec1c585e3211e25c40f788650ef208f4449818f124e097c16081eb05fa278c09a900f008e05c479c48079c62327c271905286bf2fcc5bd835f17e11fb60568b908d7b4a6499f8a1b1d02116c35e47e9aa9e4c8c92c47e38c7a525a00cc193003112ce2f38938894b11fc71884b3104239d44e5940112420ddc94f877109491f8615782a319711f465c9896d171d1f3e59b8b9b015a30ba3d9c3b501aa28bc87a47aba266470c0b690de8f271e4c854911b02ee3db23c9c793219205ac7cb479382e205b47ae4791836202b45e9478583da1e0615780ba8e9f0cd419d872384ba1a3604b81ec8c6b0154207462ba43e419424b91f08c531fcc34686290f5618d431589530e4518a634689571226250449a87230c521aca39ec08b07123a42399c603028e22d2396c0d5076a4bec9c893508013002451d4725801223d2390c00925b11c260048c7c89db00242764703801236ba37ac00917c91b6e0048d788d8700245ad44f1801213c2354c009103119fe0048cf88caf002468d464b8012347231bc0091a3d18ce0048d368c4f00246c5461b8012363230bc00918c518560048b1c8c23002461c45fb801233a22f9c00918d9175e0048c588ba7002463545d180122f322d6c00917c516860048b0e89d70024275459780122db22c0c0091b5115ee0048c1e8a1300246a444e9801235ea272c0091b6513860048c6e898f0e24759449d89a201c446f448d867205141d580d50c950206040807308e5122e6648cf1102633b2240c67f17a62ecc4048bd088eb437c21990d488bb2fac22bc80917d910362c9910087e32b3c5f543e5a10a01544a743bb8cde10321dbc4092292012c79a43af8fae1f642e0435f92de1f821a9c07708550d2626082f0867b2a1c246833d093a111c8f2433d88a654f219ac0091a8d0c16a24858485d300246ae42d1844a2a9494842bd9116309215dc00919650ae60048c1c8233002408c42b7856e0ae440988091b6d0ae66a588051aa10ade6da8db9101a353a142c6090b990a0e05886e704bd0466548811884e7002454d425d8012339a04bc009012d081e4048d9283c3078428141ff89022dda0fec0090f0907b60048b6a81a70ea492690f4819f002408c8b308177002408c40a9815e360204fc47f27f900660cb80ea8013)))) (q (q (ReplayFast.packedGroup 6 0xd963f787b91a090c4e613880518490b8e3208768850b179c23f82848597041c06842c5858a1b0c05985a0858b02c405685d0851b09543c8828e84c709541658b0b015a2f02107c7d3102d02563e98094838b1a442cd409596de0b14409880d16f1009e01384d080932dbc0248b4c804f070c0838a1b0a72009c1ad8095041e037c4be81c5105613fcaa9858d039a072c9f980cb0b2242dc005839b06260d94136420f812a184c2d484d6838b037c375897c812b041c0e581cd05c6009c1ae835b1436064c29c84d1037a120c0658591041e098c04a83130736071400580c705d640248238ff5142a022c79a83b7208205b481a82390866414204ac28d012909be531826f015a2eca04ac09504d90a361ae835b0736071400580c7051a3fd418ec5d50b7a2e7a146ca63063a24b2131cb4d06ba0d6c189839b038a002c4e280c705d63fd2107c4d1037a009c0c981070906164406580e9039607341718a1b0a72083c1318b57051a2d32189c28d04d9098e1ae835b073607145ab809505d62c4c59f85770e39083e26881bd004e064c08384830b22032c07481cb039a0b8c1ae835b1436083c1cd81c504c61374189431d988a33146968bb302161cf2189c09505d633645e783e10e39098e1758d6b178e33446948c890e39083e08384d1037a120c2c880cb039a09b426881bd004e0d84a8581930c2613342e183c7020e286c17181cd039648f406680cb0906164410787bd0f6a170417386c50eca545c37f802b0746087c564420f947a083c1cb8717056e1d9411a831305b20bac0458262862728f4203826d01160b9c3b2823725763e32107c00b068a26ec107826c85db046c0908bda85c7041c309858d07fe406a16fcced02361dda165ca6316150b165a7880516a10b061eb8d28808f1794835402787fe009c1b981071436184c0c981cd1cee072c065950b099a120c2e183c7008e1a6c1b888590b2214e41368095051b0a3422b820710122ddc4758d80851b20a45ba8d7f11d62faa136cd29020335a44048d6a808f011c1468764808f542c3098107178a290c06581cd04ce011a024c80d16ed011e93e82b6804f54fc013403f8d7e2992013c03f03260ddc0838a1b0c2607340e581010b22188c2c684d1099a032c06f80e5037a170c1e3802706260d1451e8af905be0b84203823300b2031c15582b6804f064c1bb8107020213440de86230c2613342e183c70ee603a407280df019616342c881cb039a00fc0238ca315f221e43e094250d36009a023c77309a203a407280cb020e286c29c800b008e0b2c43c89bb0f8228f400a8cd50d36101c04987ad00560bb450a90c31fde431c77d90c0808f002c3b980cb0c2648f40838a1b0a720c0c16287bd063a170415b8049167e011c9dc8cc2808f0aac5048ba7008e33620f4d3b9136d012638c800b021607a4136808b041e3e4486291c70096012416d86c50d6d09b60058a15218609b485e420f89ba022c24090c31ea610bc02590c083d31c6400589c51362432a085c33b1a52025669880951699040626881bd0905009e013924e812b2eec4758d3880db46b48db84351f2100fe0c9837702160b0496a8ca3020e27640e685e91436184c29c820f04aa428426884cd247a037c07281bd12fa170c04a8483005e0f1c3688915295a19ec2c894d303d2092417189e10d0600fc1fc82d905ce1eac036810085cf13742738d7c8203433c0b6912080db10cc222847502da44a201fc06d020246f48ad91b7218646ac3a88445007d040617391ad23664564080919085cf10cc20b88d311ae4a8449b89170c624ca2036d1c3223246e48d7919522c210bc0368e86841f041c0e58a1b018e064c1bb82c125aa328c4ec81cd0bd2184c31284d1099a48f4368891524fa164406681bd12fa170c3c7824905c60b9ca8b83c700b2534c0f48085041e0bac13183f9969a0ce45a3426381ea212c428951b2a5a0ce45d78d07008e1292107c0c705d640cc8149031206a40eca8990368217041c2f4819306ee184c08584cd0fd649f4100830a82a7271453186d48217184c083810b0bd24d7c3f5410b8b1a083c085901a820f041c0c982631496121c43381530b2a0e843e985f114f20fe40f6868d0c2602ec6f58a91137a1e1c3c6872f035203940748a430386049c1bb8a0b2a8e1dba131c867039207b40ea80ba820f07b4419810682b71f542e1848513de0f1a083c3f910ce07b405d846b016a056c083826321ee107c43385f70fa6064c0de855b2852121c415894508e629848b2410783da219c05d815b083e0fe423580b5020e0674239410788ca07b443380bb08d6056c87b85f707421f4c3468613032625144be84ff139e0f1c2428deb12e60f0c16282ab020d1196433815b083e11ac2fb83a10376277ca144263883e1d520adc86708d617dc0f681c901761d3c34686130326167423282e91bd64594045935f0d721bec1aa8a8504c64fa40ad8a89068a3e4a235c867039229fa1fcc8670392064c2fa857308d60fe43ea87d314fd15ce23f84f714960cac53f446b90ce0724346846b068a17d43a781ed0c26064c2ce84651d4e027c27e85730e1e02ea2b9c47f017629fc200886a88d711fc43381c903da2d540ad846b0b3a15cc05d8a7f0e0221ae3ad952488d7219c0e4859508d629fa200c6fd13ca1962132c47f0c26) (q (ReplayFast.packedGroup 6 0x42843808821118e17a430482908203050492d87e91d0100660818d6b00320404694401985d20e5c0da8d690032358c5ab81031ad60ba40cd8c53039a30341508c951ade262443681fd1aa5066e5ab80ad036a35a41c685e30032358c0818d6b05d218240cd8d53039a30340d0885f249651546b780cd29ce32520cdc2e904b600646b181b51ad22d5c0818d6b1312066a0dac23d036a2f1a11ec1cf05d106d60818d6b05d22d5c0e68c0d0bd200646b18a2d18a655bc6a98e9510be492c6b7819b854e325200ccb57020635ac17481b51ad2073460681cf178e00643868c53071202b40cd885f249635bc1518c948337066c3a3811b0479006617481cf178e040c6b58b57039a30343028d5309b2006212dc1cd181906d608188051ad5040e17481032116040c1e582e9130a2d5c12d85e7036a358c2d694c70e1a40644c9837918a62f1c66880ad0e3a046c19d834f074e066c68188631256228c74e87e684b72d5c08183cb05d2354c12d8d690bd2271c80c899318a654b45e38cd1288e21944288893117203241a883a9133a32547448d6284b706d44098d62836b25ac081c25b178e06d460682b31a52040ca678d6284b706d460682e9039e0acc6944103836a354c60682e916ae0acc0578d290c8a35a4a558865109e236c081423d99a224546ab41b585d2179c606825b1c7a129c1df8645039e4a143d0871b0d4239e45ab8d69178e32541c685e3076a0354396826318a633441c881b510da21c4428889d2972497449f82891aae044c053823d10b24a2c316852506da09fa0dac0d5076a43d40da800f028a0ae212dcd2908fe0ba49428e79192a2d5c1368d630b5a0a2c60682e904b61662145c3670c161f542908deb03a109b673c92850bce182c3ea873111ca463c9458e471241098ea83885f2496229c44d8d03108e356487a8103a50a3252080c2e902062f1c08081cb181904063f887cf0202040c5e38a9f0565040e0cc82e90fe21f3c08090a118a60df42f483ad0f9a09b45ab8d5304c61b346e485e110ca224c16e8c950206007c14586dd24fe3342136c2e90fe21f3c08090a118a62d5c05683ad079e09b438e8cd085670acc5ab4397839e2f1a1c5c57f023a53aca5c438782960ce4501426da8ca09b21b8c5b32afd0d36405834d219e114c868434d889a111c86f432394c62f240568c5485b312f485342d38936126486742c1a2ca55e446581da85670f3c6a982d9178e0b4c1598d63250a0b02159c2d9178e354c1598d03288e217c92582d305d23a24a3a8d6a85b30b64159cd5306460b4c64a8bc7069a0acc9d1810085670ba415990a122ca35ac62986dd1ade0df4058886d112245a21a6c2e91ac61f3c55d85ac86470b749428d6a85bb1fc415287ce85b30b7464a82e905b2358c3e785ad07922baa16cc2dd192a0f3c16c8d0305d20eac7448d6b04da51d4850924b250e314a16ecd03028a0f3c16c82e9075603540da924b116e12346de87cf04da428462942d387560dfc2f080af288e217c428924b1172325406a83d3095e335a162c3331da10ae64238d0284b7211c2468d0283fb214438283df127d07a620592510811034e2f083f510a252e408e857f09ea0d3424888ae8013072400480d303d21dec0e78beb070a52e442f924b03fa0a9c65d41fd9ade533c6dc41e981a600240f481cf17b5034e4db81c90012096c6c880d3132207f46528e89040d096e0e4877b136e096c139c2a51975096e1d580d5019209e445b8d23249651549d18db883fb20246c98279108e34420f4cd9101a626440e481e9136e07f41538ca483fb096c6c9800903923644069899103d226dc2f18ed910be492c6b781fc84b707246c880d3132209cc0f4c5e31db2214445c88091b26211c12d8d1081a7364406981e91b220ae45ed85e301a6364c0e48009039a0e2c15e42b981a6002415681cf136d0ab61038d9081a700240e48d91070e3a2465282ad0f32073c0e580d2855b00247448ca50392364415689b707522182156cd910bc6072400481cd1b7e0af2139d4cf136d034e4db82bd0676034a0fec1cd057907a610389b6839307f467880090392073c0e589b7057a2cfc13993b483932e9c0fe8cf10fbe33740f494b9057a217c92581c9299e33cc59f8d6f054e31fa0e4ccf119ba002430481fd136e4ed40e493a3137600920f4c009039a25ac0f44273a50a4e8c63f848d198107f6678800919da122c0fe82bd167e09cc5d3880519e6129c38d83bf0c160e3466e94b910ca213c42f924b0bb64a1463f83b501aa1cb4a53897b290606d461e899119a208f409f8391108e164420f8a170add09ce24581cf001107f60e6800883930eb41d48cf3245a31fa083cced1b6a1dec6c740978646072438180970c2a076c80c944c812f1c0c0e481fd066a025c0ec9019020e195a0fec1c903b5025e04b825c820f041c06881fd1185074e033892903890726191858103a6192c2bd896b04e617ec2cb82d309ca0ecc3e582b503921bd41c2811b0b020ae415685f28573062c056823f1b59074e3468581055a074c19182b883a706640e986570b0207b4ab782c50c22175c3ca885f114e533c08384e113aa185a162c72307121604ab78199058a031c1ca82b5066e046c0cd886311460b743bc87eb0bde002c1ec8fee86471e141914167902a20640b3881b1f59) (ReplayFast.packedGroup 6 0x34c21f6c3ed177515b62d885b3266215b2325c3c527421c82318c4bd06220612317d1c3235a10cc8db462d8046005445445f981d2074228ac5e716b224ac506898281bf182c3ea85e7032611fc2e680cb130a155426486a10ee21f1430585e70396260c06f80e5077a14542c983fb230e24e400a86f9018114561e58599260e145414985f90055185e49e92fa8c2b164473c45f38b5a2572173c4db0be5038e071828505ce286a309c349147d18468278f3508a641422fdd047087a41422fad04120a2112482745f385663e722f8cfa9085e3ed22f7d1e323fe10d47e045db9f6610bc7df45d790aa12922eac9050e5200822e8c60926b2500c98945bd834a4c6a2ddd27307e5115e34b84568b5b24a42d4c92f09d9169634d876b27f24ffc3e245a186e21a4a2cfd33d125d167612c830d27cd166e89987572279165e7e7921d0876482a2cac5e7028224e422d92588b13179c3b18761028242240804587892e126c7dd4585892a3cc22c1c409005516062c8841f108915f606a80f519ae21242cf8b2484034be42c482008af72d7459486e916e915de58f84db182115ce6c08db90dd231e22b8c59111f515be1c491f28acf04b4292802a8ac71d7c99f454f8c06051c92589031dd215240668a768a9b0c3c69c453f9afa32e46db8c2317ce26246da450786fe053a278cabd252d10b629f9006811b10b404644ed885a1ad2275c42d09e1139e21693ea87e710b41f9441b885a106a272c42d2641137621686ba88b310b4275401988b20062225c44b0031113622680188893112400c44db89ba006226bc4e70031111e2238018888b111400c445188a2006225ec583003111562be80188883110400c443f887e006221ec43d003110ee21d8018887310e400c4437886e006221ac435003110ce2198018886310c400c442f885e006220ac4150031104e209801888a7115400c444f88a60062146c44f003105661bd8158836306c4146428b8c8a0a2a081ca9f020502563ea80948803183c20041c581e213b2033c06703890eee3ae83ba86cf321c2b841ad86ce06b2257c9a90949129e2b38998894b1b44346449d93261a32248c067038a221c4a082810d221b3c393429d8bb20a72241c37b13f9120630088b088f30ebc4e644779b0220246bf4475997a202465d42d3a1c20b4c7fa44738ce629d2099c01d026511ae0688645001d11960bd86508887110c00c430f8b0e0062045cd4b01160c3c2c0848d16dd0c3e9428cb881170adc6a5846b061e36dc5b7947510de20b41cd89151b1e18746ce808b08c90c3e235839b1a960c3c5b7446b9a9633b42358db7250a09e465c446b99da352c1d886f328e911964ad8580861f11942c0408b867216040a285790b220064045830f1b6e1196713848d1971057e93e815f0fcd105e06891f5001d0ffe096802b0b221634203431181160062173c5010e710a361468c5e84cf188c1a44249869210aa0a6d3bb029a3d0c7f0406d8bd21bb48b2806d08c21a749ee422d969a062619d8b3e80db0ffc6f591650bd21bb431085790fa601b4216859108da067436081890e2618bc32786d3136617320c4c29f22ca073c06883a1031208b468c9576845b17a48b286f7035a072c0e78113143a13443a1865306ae26ec1d293c3163d06262f491650dee0d540d681cb0742073c0c48235044209c4abb8a1d06964d2419689bb277603c40798fe0831345941d08235044209c4abb834b26920cb44dd8f811f1e3e6448d8f6280db45940c4849d00d906263ae89a280db00641ff80b5046a37ac2cc916503960e840e787d300da0674110822d0622105c341935f0f6e09541388267053e0124abb824905ce0f347c28fab022e3e74181806f0cda0622036c06d01160fe455b87630091115e03793ac882f18ec18843ff9bd645941d085e90dda18843e985290a421e1cabb86d3007e09c4389436d80960db21f6c11d1a710f7e0368018867b0cf423c801887af30244068c268793136c00c42f785ee1ce474243bf901a364a1d9c80d19e50e5e6c7811d17cd0e4e676833b1a950e4618493c2871f495412c4387893250720c4c18912ba56347ce437d8abe00aa1a6c019069a460c74c436da58e1f8420543678bd21a32148d16505210d3e33c9308866317c460d42e9883e11ba16ec11b023a30d215cc57f1a710a5e37e8659075e32c20b3ced90236141a0abcb7516ee20245a6414d81e203bc797406d80da4aec7c6843b235504b623b81670031043e4039031092a40d204dc7db0e8a025c1e1809b003a00440ab898c805711cc0158018813704b423f8701074205342fb81930d1a1f4c04d8613139e4be405c94d10f35026e34683a1029a1ae49af87db0e8a025c80c93c1074205341e185f703261f4c06e82b9038e173497c85030212043c5058dc506ee0cc414b809a857316ec15c80b9034a4fda15cc701229904b638087db0e8a025c096815702a202e4813412d8fb61d1404b83c31cee04b43e9838e85670fb400c42a78a9e16942a6428b88fe39e4471828a852714644f34291a4fe002a131ca8d0da1096e1c480ad25f645a42cf8b25111d08f623f86090e82233450d84d301ce158a0fed1651bd619dc57583c50bd2182c389863b22c60e4c3fd855528b506d61be80b10b0a22f4449829322c906861bf8386833737241a88a448207))) (q (ReplayFast.packedGroup 6 0x168c04b4709aaee025a383ce81012d1b6e72880968daf39e404b46cb9c62025a363cdf7012d1a3688580968cff428404b46538ca6025a33ad333012d191632280968c0f181c04b458d8b1a025a2c9c593012d16462c880968c13182404b45e58bca025a305c60b012d183630680968397072c04b41cd839a025a312c625012d188e31180968bd717ac04b45e98bd2025a2f3c5e7012d188631080968ce3025c35285e7143e1b5c2e046698d3a07b231bc50113e5092e12591428c67025c022845f24b10116319807d008a18dc325c64b0cd23f042228fd08cd31134223921e8c6f025c23f86090bce19a431b86751e16487c78684510ce248aa33ac09708fe18242f38453089e3bc490b8ef30ce30bc4490955c8c6f0fac7e08fd1051a18da334c09708fe179c00a84030cd23f047e88dff1c020a3414288011f9119a604b847f0bce19a4785921f1e1a0a142288801245519a604b847f0bce114c2278ef1242e3bcc40082848c9747c47d4844f23c5011604b9081008a117c94c4637812e11fc30485e71bfe38047d48fc912424612319c633241a47fc222844f23b2420c7da46338c6610e431384332102012c8f14633a43e10ec2178fd1210647c2313c43908823f0230dcdb90f4e348a286c0970bce1c1c28644ab812e12ac0ab41c98fa61c646fe8dc705da0722307c4db2a5117de9e880968be7051c7b445dba24244a4219913283cb079404b43c98e7e1ab2104c20907922d722e9d30f28f9148694c8096839f073c04b41ed83e61b2a04bc09703d9076623f860f052d07568c1801125d502ee2178f66812f02ec157809703b1026e34585f2812f02ec3a2809b012e1f6c0ea45098622135c07e43138626308a1f7c0d507de43d2274c1250bb513860e78780893b19e4540448387de51521f4d4bf127d0f2e27a857f11810f261e48722832f30f46308b1b171106560cb819500590af6228843708863e6a004c9b100120af21d8c1f324dd0dee40282af16dd0dae4068b6e866b53fca0b430b83e628aa17cc3cb09390b2e1d888c885774284175427385f22c220edcb5f162a02cc59541b58bd21ff208cc59127a1029613980a502322fac63b80ad1a9e0ea438e8cf08233072c04d40a5839a026e325878503b60cd408c82cb057602942e98a7f03da1d3c05d809b036a1b6a165c1ed054a02ea15ac7d31bd645943c3830b0a41097638d876484234c1c41141198e420abc08c40d38afe177408e84f50c02062c0a383b907ce55cc6c48e2f10da21bc3d1885107ea216c41687470a1e06042a480d30cd200f421a83f3104e1df20acc3b90e650466346825d066a076c31381d9056a18dc090833b06f607b453f809b0bee0e8408c87eb22ca1de436e815912020b2c1d683d30ba61b6c10888b8859707b427084e90bb202c493b830501a236c415d42b58c6e1d1404b82cb06d61c2415a88090c361dec09084828597076431b86330a1219fc1f482ca8c6f533c881461980fa00aa2edc02b04762744880451d8faa18642e644f18e1e1ca21b5c8090c6d0b5e020893104f749ec9508b5309cd0886110827b241210bc90c427b888a10cc8fd4221a3da475421c91de8413135c26d8d7c83e71c9c11a86730cde1b14363863d041207cc3904209a38a477c11b87291f76104422581710cad07ce33786730966182433888cb0cea1c9c08b82350d8e196c13d8ea51d46471c8d6878f008608dc11087911f22464ca038061222a05ac86281f310ee24a412c91c9259a157403e82e3256212b4849830300420f14ac08327041212fc1b5851d09e226c406a82bc83e73a8c75281f3260240d412a804d018e53ec3e380c50bd6460c243929e84f719bc33984b30ce219d439381170cb608dc2ed82d703e609ec98081f520ae095416a80c7034a438a16bc66f0ce619c446587270d8e0b5c8f08f9d0fba0c445ba42d790fa19cc33a8727022e19c4363873d05ae1d0239ec9510cde19cc259867111961c9c363863d0e7a1f743a0c3871f7e1d04a038171226d1cf6450850510b21dfc7df81710e791e468d691c108963e423c7d1ad236e08dc21a8f908f1b1a3c97f47779a4633ec4098d208ee734e46c888131b1d1dbe19c8d108b3b1a542ce476980de50ba3aaca390cad1d463a891db1f3a10fc8e747518ea2112c21a91f68ea33eac2188fb68e531ca48ef41e3897e274c0f147419f7e112c90a473da26e55441c34729a3f610d47dd4631829618c2393c6c70d8a19bc339872109661c9c26b83c916b91c9e36286c70cde19cc39084b30e4735f426d8b6e8e1f1c3c217843b1f451c3e8ea84471f611c0e02e808c8dff113c34d890f24511bee69685dd17651bd685f906f1ff23c1487646f39eb610e47ab46ed8de61bb422384451f291bce8d68f91089a470a376cf8d089e46ba375d133088e448a368c8471a4112ee1bd84ba8d9f3f1421d92028d9b10d489446c3a50a323a360d4b910c623f435c84d48d772ac461e46b98ef212921c3c38723fa3efc21a91e08d6f48642238fca8d6b11142268fba8d271a4c8e2469b888e11448f346939f2e111c8d845db822e55ac0218f9c870f0e1c8eb843b1f4d0e1e22385da85fb0cfc17e410f900e0e1c08744f189e21ffa348cbdd023619ee66f811d17510b7616e8b888caf484c8fd9569226916ce1878b648b63136c0ab447788ee) (q (ReplayFast.packedGroup 6 0x1a001c067008e17dca0383eb096604ec17889d30aba121c7e9800325061fcc11a80d882fb16c423b40d98f264fcc6c085871e71019e02385f70af20fac34e8411088e019c32b4047827603640be80470dae074e259847f0c12179c49082f10879011e06c804702fb3c1c766867302f9011e0e980d9008e477c8f6869b280e4494033c171046a1a4a023c60903a6036409d8067080e011c487921908a21bfc31182f0880f04ec73681d50bca48642e684510a3248a2033c16f03a6036426084bf080e020c73681d5243211449148525216e462484f922f234648c4875806724aa06ba203c5b503a6036421285f72ad2163485b890f21d605ac89e41d381b23e8c7e5867303a6101c20585e50022460c303858d0c49074e3398df502761b2c14280512816146436b40d981b23e8c0e98fc5051a3eea0e9cdf50d5e04ec0e9855d0006188c7dd89d30eb23f4c3b292832875074e6fa813b0a9a020c7c48df5027605bc85b8e6d1efa3d742f285250a32182441c8fd50b9a3d240d784bf10ee074c7e940d9889e10c431986670106189c0b790b71cda1794292851921c205ac2278453082204ec775919f022e488c32b8839035e1a8c84d8877244224a406c46278276189a333c44f08a6104409d858d0aa6199c77582848ccf42dc203863d0ea918ce22784532425189e775854d887a13de28c8284887b1b2c14280512816190431e89a70a0510c622791de868311a442041b1846e087c1a090df1c8a390c22f807721a24c1c2218ff921ce125c0d8906f01de1bd45ae93230bce274a0d8c23708be434422190e7083201dc9838ff901261324290823721da43bc10482a505564a0c64987f3039606c21a0c23721b105fe0bf8439088a43320bfd0d9085e43420bdc6f31eb105e60bd81750fc2111421c91d882eb05ec0ba8179240e10e490b417982fe05e4319884082f305fc025817b0a4e0d040bc8439046647240b692ff227105e60bf817b0a4e0d040bc913102da08cc8df4341a1ba10e4872417f82f6189c7da844f23fd05ee906817b1fa210ec90f417b82f648340bf91f1085e1f820bfcf0d1e1605d4915804b13ae1884125417ba41a05d49158003243e10bc8f8804b270a48dc0bd9141012601d48d382c10fba08cc8e5832d060e348a0bdd21f085e47c40bcc04b25fd05d60ba817902f6483421b921e82f710f414691fe82f305d40bd808502f105ee21884f70af2181c0bd877f0af214cc0f281d1130a15320bdc57909ee14cc18792b9039e05ec0e68c1506660d0c1a08cdd1a222f6c6c9811b02fd05ee03b941708be05ec41344f78af212f43ca800e886305d40bcc179243e114c7e04179851a11447e841758af205d42bc86d682eb05d40bc8dd5047201dc413941702f7110c8e4817b21c905e62188fc902f213da218c431242e111c8f585f1902a243a218c179086113de7e48fa908863f02218c4510896478a0bcc17525d6243c239816f002201448c1843102f21144872443189ee1794339817d1bfe3dfc79e906b097e1edc7e08fd90ec6199c00141758be205d4218843f086e3f02218cfb502f2112c86e847323b105d66ea8239104e10c48df817502f644c495690dc904f46d40ba817b224e4ab486945f1a40e17c47e48dd523d610bc90b45f1a40e10ec90b45ef8bde17c4223843b23b1208e22084391eb120866a883e718111f063e0904e90374bc43918dfa9033413c821842f2091205e823843120811e066c988090f01153618782ad0a9920562f285f690171f4c2e648078d3207b228dc5c70b8a146a3e8c7d11811146e28d8974900317a493e47fda1a2113c7aa47ef8bd21f4c1a442918bd20a423efc7df21bd1fae21c91228fd34014804842f200d1f9e7b48f65088a3daa3f0d1ff243e10cc8f1424980fa09223efd0d50866433a3e7d043088a416a369d3c70e2e1b4c78b47c1a09210e482d446588ca0b4a3a8c2b3061e476a299c6070bca14ca224c7612a1617da15dc44905750af63a882bd0ea21f047cf842f1f59115622a91d121ae142c90247c18ea210ec22391d088931f0414684488f831f0421b844323a51f063e091dc8f9720346c047c1886247e2224c2bb087a11248e747bd8f6e07b42e18a328f732dbc4098b748f6f181c0f683b113491ed60d8880904dd1eae33b88a48f4708ec152822485770aec8ed91d10872479215dc2bb23ee10cc90842bb885e111490040978576025a0dac1b5012d12ce25980968f334a0404b41198232025a2d0c5a1012d17562ea80968ae315c404b454f8a9e025a2c4c589012d18b631680968ba3174404b45818b02025a071c0e3012d16562ca80968c2b185404b45158a2a025a3cac95b012d037e06f809684c7098c04b423d847a025a136c26d012d0a2e145809684cf099c04b436d86da025a080c101012d01b603680968207040c04b47919c6a025a0fec1fd012d1e3e87880968f0f241404b43ff87fe025a235c46b012d0dc61b8809683d307a404b4785a626025a023c047012d0a1614280968283050404b47819052025a206c40d012d063e0c78096891b123404b477f9c42025a1f2c3e5012d0d5e1ab80968efb253c04b477b956e025a3a7ce27012d1d0652880968e7b286c04b4733a4b2025a298c531012d1ca675780968e4f383c04b472390b2025a390ca01012d1c3e4a380968b47) (ReplayFast.packedGroup 6 0x44c40e2907b03f215a206bc09b220e24dc9ba893311ee113c2df907b09d603cc808826b0912116204dc9312542113c2c980850cc600d40fa82cd05ea03cc80880d721560b5416d911d0136451a17ac93311ee13ac227409b9ee20bd48838663089e1d641ec834506060874887806101350bd67b886af045245042278593223a05dc85582f501ae002c80881cf01e608b21e8c4f50bba0474460859b0a1e240442e88690306497425b814b18822d0467e80af0e1a33da128c4ef0796094217fc36f026d07ee951859322f904de1b087c905fd017e01b808d0e06017c83c40ef87b62d7454f815680131644231846d0b2615e453581370012412c10f8065863e40ba004c5910b2611b4234846303a208b40048579026e03bc15280652132474c50e849707a101960048591045a03bc2bc859308d204dc4dd81d108da0a9410f806503f6425a032c21f04560a940048591045a03bc2c9846d08d207442bc813714d6125c1e88a1d000a4244032926922f10f461ed8a0b0a4211da0fdca1d1292297c384413781a20744042803d87b61d1426e893312f200f419d83d127722ffc5238a0b028e21bc08994e8807b208469c8cc90d5207ec43640098b2203441168a6b253a0744231846908da164c3a28009007a410482386610d1213b4497892922f2087c8154009a3f204dc38c8009243904de8b28deb07421bbc505935f1bf604dc8998545243d00f604887450d9e473c330803d09ba24c493d92a107e602c424d8e8723f6045ca3c867f0e3200248fe46cf8e8a1b3c26e892f125245e410f91968d9f1a243a28661007a13b4498927b25420fcc0588e870456045a2ead3c7281a1efa1edd4cf12d60f6c94e811887b71b3c3af92830c16008472382ab12d60f6ca67853128b64ac40e886f5041a175237acdeb26be0d521edc96b07b5175630585d5281a4f1c99d87c525050f6e3058731229e391c1ed85910c4e4e8ca2d820d299e1b3c298898f05561c5c37a81d0841b179c10646f58bae02d4210932d29e201c49ab420d88fe083439e43dba99e182c31285eb0ca9082e10583db182d1bce5ed8d391b2231846b881f119491bae5a48b5d16522cd45b381f116191b3e36490fc8d9b0aac5f746b798121ecc64746b5867634c22fdc5fb20d91ace5c48bbb0c8e2e6234dcbaf188602b45a3453d86762e9a1d3c3a728b914ee67b8d0b10123422170c2e1001510b629e842d10864122216c53b085914f680890610a7a4132349cf6b20f203c48994691a086416c816900b20c219b42dc45fb9e7e03cc7ed44378c9e19348b5835b13790a363e085fb086e0a3482544439032205c21b8443207d17d62fa87cf051a110c822467b8efe05f2335c58b02f9199e26d82b314b1195e1c395310b2f165c32b844108723efa32bcfb3089e47f22fec6090bf918ce420800d2a2e000c160857b855615ea317c809184d18a60fa92a909d9189e17193a32561181e3cf80ef01e63d2a2d2d14f0e6216922c2c609229e1cc43539404893312642c2429d8afe0a722ebc5d70f31176e078838a8b731a1c359930f04b116d62da843b089e3b6a2dacdf10872378a1c7cdfd1b96374c6e3889f1c020e3c0d740ab82d602aa1bdc7d527964a0a08ac11506f516c684087328b3713d408e87470bba1d2a2c3c47f0c12253439e454d80e21cca278d3070a41112e88a9113085e444221fc5db089610fc88f44cd82ca058c0e592f0895744fc21c913686f70dec7b34115822a44ac227912888a7166c3a9913488a3172c2dc95312a66243a05dc0bb22421b347b440bb817610ec223911e88971114217912a85bf0b7c22586e505b9112e33d82cd02421a4221fc7eb0bb507760ee8b76886343cc8a2816b1fb1036606c8431236e113c8dc4431888210ec8e14415862212aa1bdcf6b08723da20bdc17b06f6436421d90de880f1824266437b82f6208c22790d482ff05fc3ef41f78e9a18a20f1c1e31be211146ee41e3889e111c76441df8fce1bac226844f224102ee05d8f6483bb0dec5ba41438a3217942e68ea9280504ee0a38b1e822b10ec220913281b33e447c784391f29019e033862e815715147d5406780ce10bc22291b880cf46bc21c91aa800f01dc4e993228007001c00184f1008e243ca9880510d95011e023831101561794023843b087e484c2c6800309e2149400393bf21c21464775813b0582188403385cd02d644d433986cb090a4bac3478165039a1e1c0ab40ab800613c4003804723f6114436793bf21b605dc11a91ba80cf0144975953105265002023cfbb008e000c27880071f6210dc3678df50276019c028953105261884a0040678d96011e00184f1000e3ec47dd84370d9e4efc7ae867302de4bac48782091efa005401780510bca14942c68f39082e3f5420a866b05b61884160804709b603bc7a48eab055e3db423b8147029654042ea8c02808f08245ae80471626073c3848a8b02ad011e0ee8115016602ac412887f03ed001e00180071f623eec21c8fca800f001c227843b2411001e90c844123f5000e00180470d6a1ada001c047000e000c0338fbb0886188c7e24067808e001c001844b088e188c90940079bea111c7754003808e17dca0383eb096608d43c980670006020c7c481df2306006c09d86131e923db47dd860903c63f4c140841727e6050c79c803d01de))))) (q (q (q (ReplayFast.packedGroup 6 0x179404b85f700ea013420882af01b2072c3c6843f0252049c098c67f1bd60e8463483308253263ca3f81e6824f025c05984110a8a05e415585d481b30a9403a80970166104406c817f009a289c11982ab0ebe019c17584d102da22143f440d9812e07444b5807508220134a0b92ad026601c421f8987122a15143e1817d0fc102ce04b804d016601d411b8a270eca0abc155872f0e561cc42a3817d05d6030e8288433208102ce03a804d0822072c0e780b322be459406180d90f1a10fa06cc2370099030e0268237028e104403a804d054a1d94119871b0e62019c0ab81f50d6e1b32059c04d012e02ca03ac097009a01d4059c2ab18d101d6026809713ae012c205867d016621ec0e78dd5012601cc20888412102079c17181750a8a12ac03a85e522be17dc2938709152e26ec1a2861b0fba446a059c411009a025c6ea8841009642040f3840b05c605d42a2867d0c7e18f4049807300ea4a942f289d71cc60aac2fb85270bca151c11982af2a3e0cb44dd81ff03b6400a04bc04d082218249ac80712102012c278404d8822036402685e70c12162c23f93590eba12e4259953b09c22b42026c0d908220d8c15e859903e61afc04b804d0b860b944cd8406812f179400784170bda06ba026c0d9082201342e58761080d013630480d908220d8c15e81f30d7e0ebc2cc85e50b9a121401f804d0ed617bc2a280bb0ec20a944a484d0809b10441b182bd0b32179430480d903e61afc1d785cd090e104c29b804d0166030c731809681870c44304841106c60af42cc80d90d7e0ad49f984348167004400e8485007e02cc0e7812f045a0f7c1a28fdf062e0c6c4c6813b017502ce1c38485007e1d9c28281f3026624540598717055205ba059c2cd16ba000c1558665165202cc370899f0f0502ce5ae8dab16521ba4001404d86c6104415e85990bca14dc30480d903e61afc1d785cd090e049c02680c3005a04a405980d9012f1d8c18883630c1e0b04168404d86c6104415e85990bca14dc06c8131009a025c2178311086b1d8c30782d0885f10441b180b301b105be0e8896b02ad02ce1578235045a0f7a04bc36308220af42cc85e50a6e013430480d903e61afc1d785cd090a19fc2a3809716ba2ca4589816f016610d421740978622025c798842f885e3cd21b1c3630be203621b1c0d925d6004448784730822149430482a50ec61d84157823526ae0b04268896b129219ac3d641af81a2168c007416f8dba2d7423d8b291b5601b45898e950bc220fa06cc411025a1664015852702f614942cb85190e8a0abc068841301b20d8c220865f1bce3794142816f022e503c0d7436381b20abc208812d054a1664015852702f614947dc831102d604544a484d103ce1d7c160815681b30abc208812d0b3200ac293817b0a4a165c2f285190b6a10e421d8def050a05bc7bd82db06c6547c06c822d09b633621b1c411025a1664015852702f614942cb8439087616d415785191bde0a140b78f7b035e21dc494821d1f0e45e41818345122a0d8c9d0817c88af115c8bc457d9e9e3dd40b68f5e875b52ec42888b9075a03222b4c60b1005159e068956f001d14ce1c68d4c84af231412b44f98f3e181c7f380f11e7913860c881930977056c0e844718a42116c3be43718abe058a0adc1cf039a056c1b881cd039e0aa414a89ca857b11c415e4371839a182423f82a30a59050e02881cf06e2050c2cc8555055e502c95c93468813159c9af4047808e0aa420444918b221682204c04716ba10241688d7d09f245d438d8c5b039a304406780ad071215f43d9872d0622003c2e781188813011c5ae84e1179d0d9604d914085a30abc023415b818e0a8499740fba99e011e25d847712d6011c23b84bb01f6079c1ed898f28fe324c9e4944325d61cc49d194890176101ca85836503e6056a023cb5d01f612ec23b860b12d61fe4023807d259a453a023c0fb280e12ec23b896b0d3a0f6c188898f0fe21cc49d1914f05a210642ae859906ca3d847a08f6f0ec6124402340fb88ee12ec204850f0a6603ec0654533897611dc204850f0a66182c3fc83db2746453c20c855d06ca077a299c60b07b61cc48a7896b0eca1fe49638011101d143e287896b0a57263c1ed81e70e62324c96387648a1f263c1ed802b03ce25aca3f44098c160f6c4b587f906fa4e8c0b1437d8e46211c9b2840925fe0df20edc7b503b513e66c088051afd12ee6be881f1a61075e33181d6811b0cec25d40618d160184a3e9423011913be33b876b2782260c3e244b78bd2399224fcd25101a33ea05bc4e3015e52fc05b43b18762201c941449b98f202b45f644978dc62faa236cbeb100a2fb222ccd93100a3642206cd070f4e36021f9c5e102cd0f6608495452636013429041db83b60f6453180ad17a10f660ed8a6318b90bd6175869120390b9627e84f90b3109ae612862f181109562f5929a8447210410dc58d0a6507d619d93b8838b127c6be40d78c12173204dd13900623dc4231913108d2449c04d91070436088c887409b81ae44c4344866301363dc4234912700861d6450884ed11661224498892f20224a849818e8700d209549b9907a81af1184231914122723dc404dc759006100ce29584ea8063113c26e844f0b2624cc47b809b220e035c01880370066404489390ab0d02103422d82e50912) (ReplayFast.packedGroup 6 0xd6425d878f1b8a49c205ec47f0c12133c0ad873d0d3219bc1d7810914c202f42fc41098e7a11fc30484cf0dba298401c80e281cf166436b40c18156030430a80e70072378436e8439096611446f740e78c2a1cf42f38609050a18943eb85b502121a641138806818302ac06086d701cb11fc30484cf00f20394073801109fa13fc2e385c50b221df4084953b275e092c08a8657000654ec2e385c50e7a1c6c23f8609099e033416083e5028612ec3ee817b1b8a353c65d8c7702da191a084c591021a1cf2060c4fd09fe1cf406085910212043601586990881042627f84fd018216442e285e708fe171c39e8609099e026425c8bad077a1df428f840107e61ce40bd8c93039a072c02484d7072d030639e847f0c12133c2f3812d057a1a643398099018102ae05586d6818317047bc84b88157379c6f282850156129c7e0810d08fe179c24486090ab6146c2cc8fbf01820584a03845b03963ee47ce83d90cc21a1c7ac947d24e60fda060c10d08fe182475584ce815711fc3048f69083a03047e08109099e3eac2a280d1002e073425d80aa821310740608fc10dae16646f38de5050a1224230845b1f7214847ce86610d0e149c7ac947d008216ea060c6d71bce3794142841d08ae1a9c8c381091eb2007400a80230ee23da423f880f08e21f143df87911f3a11ac28a86f90f5603047df81cb0a16051c60a4457a30e1dc423f8609099e1cf436b8f1d0b320f6c94280df279110766f38de5050a10742aa86d6883b379c6f2847f0bce107417886d6883b1c9c7e08de71bca0a1427e860908fe179c4e78f69292a133c7d5841d11b2223412c8f8500f61a942208099175a19c2220c47f0f2200ac20081ec81571b5c6f38de5050a11fc2f38bad015614e4178855509fa52547d586711f0a0f8c22b40ab9ed21b5c2998f590bce2eb423f84b51bce379414286090b32116c1fe84cf0e7a3eac07185352792110422581cd1e3a03440558fc08a6b37948c385031f824be42a281ae8a67179c5d6847f096a379c6f282850c120f64084851f168a073c2c88fab01a2461c2a28fc08a4f06941ec45258e6611fc2f386091cbe109c18884d70a464c1c6f28de7253e1892291c7070e661a8c23f85e7097212d45d686dd13ee117c1d7803909fa027a103c2071b2110362068d728a332d1c0a28b1e8a1f17ac0c882e308f1081e1038d3889e32fac08e8d9089c349d438c445d815e11744ee44a9969a2c4c70f8b64887b18340c98285087a13ec2548ad10c3d1266023952909322862255c503101510f625485c5228610f2254c0150022100ca88449f8b92172c2e194012a8e014429a409980a202621f2c5bd07c911ce048808f0059112e3eb8501050911062f386370655078638a87d303c2173221dc8d10ed109ee336827a860f4c0c4948697060d10d619f800a88673e34860816b222110be86084452189106e6ed8de5088a37ba20cc37f0a65105e331862880cb019482542b98afe0ab415c441388ba2eea183c95d0296106a172c68b060e174c18041f383e616642f2894d05ca17321f9c73d050a201c172c2e513350fc6038861887c73f047b4830d1f090f2e27a85dd079604746428d4e87bf035436143d78c161f5420c80070ff50e561f88bba870f203440883311b250db624f8d2086c726e419c959a86af08fc05681a286632f0c26a43178a4a4f049fc86a7004109ce3b58f1d27f21d92113c90f2a76076492d4173878605cc29141ff88ea323a0bac85d0b5d025e010809702ea18842cc85e5041e149428c80d103a206446f585cd0fa2051c0ff867909524b2a0ffc0030f1a44d20bac0970c42083c2cc80210a4a03440e88209032237ac201824b0fa2000c0a3878d227a10e489640978b32008429286dd05821f4404b856b0b2e05d421c80d10f1a051c89741758b32008429286dd0582025c2b585970fa247f4068878d028e12aa04bc5990042149436e82c1012e48743ee87d101a22dd40a3831122661e347dc409780421d5c0ba804b012d05d62cc80210a4a1b7416094390b2d025e2d8820880eb2034664811b1775008615d85990056036403a878d087e008404b82af03a2051c0988174825304a40be417598123094287862e804300ac03a878d087e03640ba81ff01a2051c3e881270c1600841e2835722c607420ffc0d9041200ac1548c69039e0bac061417580ea00ac726820b087d01d615d85990bca00ac0c9860d039a05d472680b3122a01d415b8985019612b4958945b0d42130c23c407581b20aec2cc81cd02ea02cc48a804701a200ac726843f0296072c513804d055601d4531827282eb0aec2cc85e5005603640e58a2702ea013403a817985560baa0bac1cd0056072c5138209018602a60548d7d16de02bc5f340a981520bac02489c70f722d32054c2eb13ba20340ba8653015220420bac81f015e0fc2061c0c300e904ee1f18a0a81b3036401541339afa0fcc676412787ae308a06cc5210a9a4c1a059c9bb068a019a04bc04d002e03440078b690ace289c33f839513020db403ad0472096111481f404d809a0abc068404d809a104403a80970b3208dc15d4097882201d43048097009a17940598f790bee036411c82270d7e1d7401f84d105ca01c484082af260e505c00a85371d5619343b585a50f160cb44dd844b0a8a052c3f6853a81b3)) (q (ReplayFast.packedGroup 6 0x1824a67896b0ff20f6c0ac80190b32157426893a106b209b43a0923d0f6200fc4c783f126ad032618780fb01760c4407a80c928e64d6c0fa93b907a60484a5e88ba819304a405d80c901aa0a9423a40c981ea02ec07d81cf06224ee40be8831019103d609480bb062200640e781cb07320a9423a80d501ea0b440be874105661ac207ac609017604a4152847501aa0aac18880fb0032072c9ed847f0efa14b4053871b090603d463c884911324d42094c1cf039609aa07dc1cf039609ac0e783b90756354205dc1cf0396055c136860900322d740e581cf0bd618940ab859928d62d9428c8633056602ec30485eb0c4a00642cc81cf039644848a787a10aba04a40b340bb8ac2453a00cc12f03ca163402680170af202ec0e781cb030e453c9d187a1026203ec0d586af04160a9c484890d11c2217400c818509b60fe20d5c1ab0a560082098c609025e07940c882b51bd604c403689150d4e10220c3c609025e07942c680170176072c0c88187056a37ac098867f027601b448a85590e5e0c5caa384090c9605840ef814b028e15dc0d7cfb903ee3ef20c3c12f03ca163402680170176073c0e58187035e1e340be8faa835f05f46eb826a830f04bc0f2858d002e02ec0e781cb02d255a40be826b06a617ca0b4c1690c7a1afc351842905561b4c3b2416980fa28fc264842b0eca0aac9e3412f8c1207942c680bb039617ac0c88a9f025e020c23f8a3115a2161c36f84d30d4e10a4152894927924ce4a3f915f096a255428b838f124104be0c885fc81771c8c30485eb0c4a0c440e780bb0faa1f4c0ab40bb8622073c0e580bb02d204bc1368156825f073c18880bb02d2061c097815703571cc48a785850eca189c1558daa825f18245ae8b69039e072c2f5819103aa07cca038613090a12fc01f89ed02ae15a409781a507f22b0c1a28a04830f061c2d28156830f055c398914f0eca1a9c2774169810a072c0c88a9f1bd619fc09d806d0ab214a4aa394fb069a05840b581de81771824042819101760ad454f8deb00da245420440bb8622073c0e581910bfa02ec009801102ae263c07581e681770c445b48085039e072c0ab93a3229e058c5618627081602ea0b3c0bb0ac217ba0acd4cf0ca9043e232810e828705640694137989a202463b41259aa22fb470f8d92821b002c17784a481b702049a440c1901a2a0a039c073042101765d98c8b188a2d7411f826f0712098444a924903de24fc26386fb1a6624544ed401b8e2a1b74063857905d6006c6be8be718e217841c48e9510ca218c427889311fa45a465c92851b6e1f3402e85910b2636746c7859b09ea18041f5829d01fd0176104831101f9006e175871500ba0824188801b18b62f3c1c481c10236047452b8cd880371c5402e8311018e006c5c480c10a0a1aec08d80b68183545c3338c6080bb0bac38a86dd018e15e42c885930182138c02e8b8918ca31842f0859b09ea1d1c1f5886311fa03fa02ec6dd0e2a16442c980c109c60bac063805d01b62f6c2ec84e305d61b7425188f310a6225c07c8283019a0bac38a85e9018e182426f839b0fca002c1798ba681b7164c2c882eb0e2a17a43e980c708f6182470b81e10b9a0054280954522ba3fd4804816b02da3cd4119903480bb138c2c985910bc20e2474a882f296e29144b1814f10be2194431803506a2090402e924b11e223f425084a307d619b42d580ff09ce36144628a4701b503fe2bc811d0a221de4252800b070103061758c5b179e35cc6b88389066217743bc81ef094a168c1a88cd90e3a34c205fc2eb0af2082418880bf18b62f3c1c48e0b038235c408d891519b102fe188857900362e242f081670d76047405b401b8af20c445318489018e138c3a286e720a61c5431d9421017e1424425884d10a22244476885b1d2a0a0c2508187030a07ac1f582b302262f6c48a858d174e2f7c01083830c62051c1a9842b22d22ebc5be80590036283c5cc40bf8dce138c1998509109621444768e9509420fac1598bdb122a163429e8ba700422eec19b95690106168c5d784ef065902f635a8cd880b71cf423f85e70c12115c350939708f100e605e80ab091202fc70880391bc237bc02d87570e4902fe06080e7017a02fc01583fb0e7a11fc30484cf0bce043407f864f0e563de4365815f02b60ada086c73d0e5e1cfc32480c101ce02f405f847f0c12133c2f3810d0396073c9e484ab056d043623f8609099e02f409680c10e7a1cfc397864901ce02fc01585e7021a0adc3868298821b07349e48503263617340e4836f000204da07fc0c101ce02f405f802b07f629cc39e847f0c12133c2f389d1075e112c97c828501c625f43ba87430556466c07f80c101ce0aac14284f3035e02f401583fb08fe18242678a7301c604b42bc80cd0bce12243658169055e029c99c8527035603bc13f807b06ee03d4a3883a51092213c11d854f117a0ccc60481099b7a2fba05fc02b025a1cf423f8609099e0f6c23580df02121b2c0ad84bb017e0a62084d28508fe182426783db01be4f2439e873707f627ccab687d50af2179c36e84b100720a1497c84790eea4ae43ff81d106b20e946f5870924e2044c4aa87d1058a4f0a05ec0c101ce1cf423f8609099e179c34c86d708ce1e4429086dd1ef21d743378039024a11e41d7828525f2149c05e87ff130a) (q (ReplayFast.packedGroup 6 0x2cba055c6090efe16643e985e9007e554412481c7130e0d643e18167036901de304877f0fa617a40e59443084a0d24391855f0bae2d5425b800b068a26ec7978433088e40d2033c1cb02f101760e582ab018e001c01f82af02f201341888156809b05f479a400780421e5c22f8521009a0d4c0b486090042013419780070f2e117c2908233046e072c155877f0b32245402e806705d640d2033c2af055629ac175905520b207dc828405d8c1201343bf8599122a00843cb845f0a420abc02e822d09b602f202ec609009a1dfc2cc8915000e08dc3b286dd055e00843cb845f0a4201dca0b82330822072c15581b100ba136c5948b130236066c59d405d854a0abc1558c5b00ba0bac1828c9a809b00843cb845f0a4201dca0b8233043e08dc20881cb055e0aac10d8425009a15742af832d00ce175c4dd81b102a6271436a84db2069019e0e580210f2e117c10d8521054a0abc155806b0de5013630482a5055e0aac035804c800f1824010879708be148403b823703960abca2182a5055601ac99184c90436001c026c77f0bea0c8c37540078c12188c2af800706d2071a010c03f03960abc15580e7015608dc1178233022a00843b2872f0e56019c02685990a8e05ea033c237054a0abc155806b0436088c033810b0de6175c66e402183960aac055822f022a08dc4eb875f004e008208ac73d0ebe1b2a055c60903960aac08a875f015605049ac40ab83561c8c0b7802b007e072c15282af055601ac0638227096e02ac37541ab822a1d7c395872f01ce188c01f81cb055e0aac02685990202151c063817b82ae05f40ed9046822b18240b7802b01ce072c15282ab0eca009c2c584d122fa0134a20894902f604540b582eb1e6505be30480e7007e072c15782ab0d7e1d843b18589004e48f4001804d0b32151c2bd83110cd63eaa073c0e7089204b2073c1cb055608dc117828d0dae0baa055c06b06223cd4391832280d701ac055816f01ce0abc3b0802703a1039e304816f01ce02ac362806b0a0a1664026877f0dae0af40078335047208c4513845508861384175416f81ce14140b78599007e1b5c0ee416f835601ac0b781e78556031a0b7c1ab007e0c3c07380ab0d7e1b141d7806b055e1d8ca2181d103ce501c1338e7706b2200402384130cce05ba0f3c6090efe194402341ab81ce02ac3b184b281cf0abc28280ab121e179c35f944303ce039a055c0ab00d6141402581ab0a4212cc382822e835706ac28280ab009601ac19a81eb02fe048408e82af007e0744013872f0e562e9c0d6841283d701ac0558a27035614140258335082210940f582030cfe175c157944303a21fbc5aa8345137606c436a8153056640c20d8c42f0361080e055806b144e1414025804705660abc023803f02de05f422e904083d702ac282804b007e0776304877f008e1d4410184db03b906ae28280ab009601ac2cc80210f2e14840bc85f480971824420845f009642049ac40ab8c1206ac055806b0a0a00fc39a875f05560abca2181d103d6080c3118599044e0504081847f0c5a1e144889549253e05bc98d855d0abe0c441c74227896e05f2101c6090db619ea0f5c33d0056078c31189d30b3106ae055806b0a0a0abc3b2944303a2032c064951702fa0cf401581e30bd21bbc2cc8425069206b45aa834513761bb2064c6090db61cf42cc8425035502ae064806b0a0a0abc0f5810301560c440b741eb855e0aac0358505096e011c0b78a6306220eda064c33d0c4614142cc82010056157c0ef855d0c9601ac01f8425084611fc26084bf055e07ac15581d1061a032410b8f85089a465a100c02b067a08047738ee505e1080610082f11bca113475e42019bce113475f41eb807e0abc3b282ab288606ac06380c903ee0bac82a40c9818e486c7dc90510fe60c44147406b8c1214142f58191039e072c06487d3074219fc54f877f1bd61d6c8b2859900da1bbc33b85391d1e07ac0f9855d0aa62a2432581df078e098c4e9879b0ece0a9410083cd0606089c376831500d61674125406b8c1203248b286ef0cfe2a7c3bf8deb0a0a166403681f315120e842f5867703d615743e9855303220f1c131879b13a60a9410081cf1d1e072c1e6875b044e1bb418a83030ece080c0ef864b0a720964035940904c205ac22387fc84c33f347d08f471f0e1fcc1598281193d0966222844f03ee3e92035c06b1f0e111c8cc406b80d61a5412c888912261ebc3f9918b20c63f3441b91ee849746840fb919c844f182428280c90efe16641d08a9f00da37ac8b2867703d607cc2ae87d30aa617ac0c88a89078e098c3ad81df039e08b405e817105cd07ce304877f153e01b46f591650cee166433f83a10bd60ffc4a28211210231a45058263069507ae2f5855f00e60ffa064c03f019104a60e585eb0c921cbc2a840c98556073c0648d4f1aa204a405d8c4d03d611dc32182a5191d07ae30481cf019202ec18881290a0a17ac31285991aa2072c15281ff01aa120c053877d1926148a0f3c6c9044d079633682d681c7038c39941e1808209ea0ecc06f060d075623183d6838315fc2cd400788c6001a0d5c5e703b1057e2f4815e80db0644036409f8bce027a0c3c46f0575059e324843682b31644174413183261472097c5e7065503ee2f489c6802f005c5ef40f58bd237b201fc731229e) (ReplayFast.packedGroup 6 0x49ec15580c7034a1eb415281cb2756001c02081e11ca6023c3c9804f0ebe4a9c06240439eca44440bb90a4806b0ccc10e82290096010c8908f6520ea43e407891090cc600d4030800680870a94157800707b61d1433084ed126224dc93d9375011e010c0f084e7072201dc135408f822e3d7c8388037806e16fa025c229043a0abc00383db0e8a051c0a58c1504d601dc0b58121023e105c7bb8f730cc216b4180403f8c1200fc02580190042001c29886c90e8a023c0e58179013602940559003201a40248028f29043a08a4330803720023ffc34584ed1422105c0f2901f05b102ae30480070a621b240558f37206e05ac0868ff881570abc068814b000e1b24015874509ba0a94498892f254224a418080ab043a08a4796901302d6075c80f8fec81573cbc814816b044a08547f785d70015029600386c90e8a087c1198463205240dc818900320661a5c33081d90b51026e00386c90e8a026c0b68177201a401479484dd045624c40f08ffe8137182419981cb055e001c298809b0f1e12941ad8359001626ec193821f0149026e304833303960aac01080070a621b2404d8463014a002c92985d70d5608ea052cf2702e23fa204dc333000e1b24015821f01363fa47f68ff91fe21984172409b8c12072c00c80070a621b241ed800b0522175c3c4875f0d5a05cc3e1408f8c120abc06882a5055615e400381d1182a282c6f58a9d0226494c03b8463011e4d5a03bc2af03a237ac3bc80070d9201f46048083066601dc491823b042a093a041c2a50556001c1ed88ab021101f627a88b907ea14442ec8c1080ef2464604404b8c12006415780d1054a0aac0108579000e14c436483db0366180c0a3830903a206e45058deb10de044c929885b105a4f0c0c08333010a00ac11d84110f4608542a4824f09ea337419d8d38807f182400c82af01a2510c15282ab0042188c2bc80070a621b241ed803f0f86175417188a500960b1c3b286490c9e1dc423c84bf090e130c0158473130e0244119808f022207445d8800900d7044c1c8826a807f0abc00383db007e072c13582ab000e00fc0e58019055e0344152802107b6180c0a38309037221b40238157112201340ff806b0fe636e44778c7880d7001c3648745013618aa02ec019055e034415282ab009b001c1ed815703fe09ac3d9813718f1012e00386c907b6175478e8764807f18240038019055e03440bc81d1054a0aac01085790a6200fc1e18e77019a1bcc022c00707b617fc023841302ae07fc2f083cb023a38a4432884f01f2125414e83570c0231e201fc019055e03440bc82a5055600842bc8609000e14c437986c907b6011c209815703fe17640c587bb0796047442f88651206224c01f835711de1b7424785731a460974240403f800e0f6c621861d18f100863048019000e14c436483db0e8a1b6c3bf8625001e17ac01087c305560abc1528179018e10b4112803f067a08ac15c82f4807f182431285eb000e1b6c063877f0a620f6c1f586f30afe094483040218c120c0c01086250bd600643bf800f000e1b6c29886c907b60aac15782a502f2031c3fc83c31cee00fc3b285d50de615fc82f905b03ee418201fc6090efe003c00383db1e3a132421640218c121dfc00386db0a621b24320864f00420aac15787170ff21d941e18e7727161324540812c8043182400383db00321f0c32786410c4a17ac3bf800f0db614c4364874505560abc1528179018e1c5c21682250572402c82d906120ba40b432e85b88033001c20f8490800f001c1888020800f0abc00381d1003201ac5b2402180d60abc00381d1003200fc02285390042012c54481f280971e0469c40218c1201dc02582af000e1fe402281d1003201ac60a8021253a510c02687d30eb607cc54e83490aba157c27c81df028a0172026c04b055e001c022853903a20064035803f00420aac0238781009a02c4623407780960abc003802103a200643b1890f033a1262025c609055e001c3fc804503a20a9401f8021055653ec63481a52756012c3628761046a06740d4935702fa45ec3d6404b8c120aac0108c69055e001c0e8801922921fe4022806b182a00ac2ae855f0c96077c0a2804b0ebe01760d784db1ae1012e155802118d20abc00381d100324524015803f253a45943b2817d097e0802022c609055e001c0e88019253a0112010c609055e001c0e88019253a0084022c5990c49008630482af000e074454f80bb0622006494e9443054a11fc09482970966496c02581a50072109c3fc80b90abe163a003c609055e510c15581cb0042001c02e85e70b1211fc0228265084a0a5c31684b302824c6c8828b550f460d1436b82ff03a50116304805d0206072c15585890bce001c010803f055e510c15280d10202020c3af86f10dfa4a3410680c91292070c02280770e162a5435e84032b3a052c0ef40778c12017408181cb0556179c080875f251a070c15786fd28861bc410682a51292105401f841302ae008403e842b0b12011406686d701060344003851700ee52340538521087a51041c740778556029430d405d8c12001c010803f03960abca2182ab018e01743bf806700ee166448a80ab0e5e1afc35387650dba039c1888f351e7a3cec79b84db03ee0c0c20640e7854a0abc1558b2916ba08b45898e9510ca224c2b7819b047e)))) (q (q (ReplayFast.packedGroup 6 0x22e445d889910a2216c0cb81850306021c091895d2925008600386c91e6e412c7f2896120a100763048019027e001c29884a8802b182400c81d1037e001c2b8944302061dfc4a4867f018e1f4c29886ef002a004c12982e10ebe001c048822900b2116c26840158c12074400a8019000e15c44a481030cfe031c29886c92922020401691a90fa617a41ae80a301ba1e3a00ac019037e510c33f87d30046005400e8151068a1e641cd86ef04a62be200cc60900620c0c0108007006611a422d8019055e034415585790a621b243a2803500963da47b38f6b0d12013c8808f5f0cc613b44978929260645e40348f611e8208746728f631e5205e401d81cb007a0b3420b404f8c12001c010803308d2012c22d85310071012e3048035000e0084019845b00320abc06882a5055614c436483db009644a4027810302ae03cc078900720ee07ec56c87650396013638d804c809f44a415782ab000e0f6c0278157016a031c0bc9006809f03cc078900719ca41da025c609006a00c41818007004200cc22d8019055e034429886c907b61d140278057220202d40ab80470112012c07980b12266045c48b92a90b6d012e30482af000e0f6c0198531009e0064068802108b600c4181803500ae02d40ab81cb0096180c03182a505561b2402d80cd19261f1c0db840f201a196c297804c80b71824003853100320abc06880330042116c0188303006a013c02b80b507b6055c155805b201203c47ee405b8c12001c22d94fb093e133a02bc2af0396012c3018063000e122407780570e66122415280070d921d1406693c9036e0454392831f013201ec8864057814e0452027c609006a00c401080070066116c15782ab0a6207444c38ad9022a018c00386c90e8a44040bc8fff201a16dc344859e806b18240188007004200cc22d8019055e0344155853107b6051c02581cb130e2b6401a816b02e2013c02b910102f2016c02a800b086a103c320817280b705c40b580070d921d147f58ff91fde16dc10e892f03b23fb202bc60900320abc0688033000e008422d80310a62051c02581cb130e0aac56c8114809f18241558ad9000e14c4027811502f1013e7f98435206500d630480070a620abc019801901a2051c0258035009d012e00383db03a2012c135404f8c1200cc0038021006211a422d82ab0a62072c4c38ad900ba3cca01ac019055e03440a380310042001c01984690d92151401a83fd00aa014402b805b00ce3cda01ac60900620084003803308d2116c15782ab0a62013c01a81cb130e4d2c79e805d807205e201ac609000e14c41ed81d1006a09aa027c609000e0084019845b0a620064157944307b60b8c02740578d1205240a382a5055e0aac0038745005e0ff402a805700a2016c0e5898702f2033479a8f2b1e4e198c20b816d023614bc359405b800e0f6c0e88a0b04d5013e02d840e806b52448b240318c12001c1ed82af00321f0c010803308d2034429886c90e8a00d46c98d112952052c3d39141006244e201fc00707b6081a01ac035000e0f6c00c87c300660abc068803f0041012e54f80b4807f1824157857907d60f44003846908b6510c15282ab0c4614c4364804b068a374411d804f0eca1c6c14d86a52522004401f82c11222556a01fc00707b600fa027c609000e1b24157834508d20aac6e8823b07d6116c15285310ebe4a8c268807b25224d7c027858b278d013e157800707b61c046f5825102f240f2025c609055e0fac1e882a50556001c29886c907b6010c3af92a300961c042eb80b50d5a09440bc821d2079012e00383db0826072c03587288087001c36483db0eca1e6438d803f8826072c02640358c1200cc00c82af01a20a941558021000e14c436483db137600d401f87650f321c6c1b18cfb0fee354201fc00707b626ec01a83670f8611a41f580d12546010c0e88729025652441b186bd007d010e00383db03960944021814b02e21a6c79e4043800e1b243a28364806b1dbc69c4033806600d4290403f800e0f6c1358d89040d00d6019847f0c1200d415794430042188c3eb85cd0eea4be401987910de21bf4324847905921c0415282690ebe006415580070a62101c21185270a5a134c4be80b903864b841bb83790746519c17e8609000e0f6c15782a506ce0ccc0688531082600fc69c8dbb19f500fe00383db004a0ab201ac0330f221d7c00386590842101a019c609054a0aac0108007007e031caa381cb275600cc231809d08e500ce30482a5055600fc06381cb2756069400c82af01a2001c29886c9005600d402181470065010e0e582af000e1b241ed8c1504d62c7c34980070d92010c0b5906f01e2437a021ca9d03960a9400386c91eb63d1c7e6816d02423e5410e84211f0e093c1408bf08067001c36487451ed644cc891907901e200cc02f40358c1200fc15580c7034a072c00c80210af2001c29880350d061a1c342805d000e0f6c6f58a9d278210c201ac2a50556031c0e593ab034a0abc068800707b600d40218147182a09ac6f58779009610cc0b8816d1ea9012e0a580070e8a19842768931125e24a4180804b02da05ac0f08f81043215f2025c00707b60abc0a3826b00ee01f46048219010605c47a840438556031c0d287ad000e0a940e593ab0e8a010c33084ed126224dc9ba804b1e9a00dc834404b8c12) (q (ReplayFast.packedGroup 6 0xc60028be6805b00141584029800a35f2012c007000a19149428db5197252ac06a83b510be492c52382cb0da2003a010c00707ba323a00fc54f11f100761518ca48033001c05b850707d900561518b98801700146118d8f17ce050c6db4007800a001c00a801c800f00740e681cf003e2c4c0038b1f0d8e168c36e877900162da42b88723000a00641048b5d16ca16cc159811d0a2623fc47884a105520baa005c01d077200645ae85e12ae6034c005401f800a215c00ecb77000a00740e78b13250a2cd400c8b5d16de20bc1548b28803b2d3400283cf009200845b2801d122a2cfc0128b1f003e0e843a7877b166a09e45a3401f804a2c7c00e802116ca245459f801916ba2c4c09e92850dba2cd400f8b29073e194c5b48029168d0096002801d00422d9448a801916ba2dbc07d901916522c4c373818903350086002801d079e00845bb9285004a2c7c07d82b0804b182400e802116ee17a4012811916d24a1459a83a906be362459f87a1095e1fea012c005003a00845bb80190a0a4a1459a83a9079e1c3c2cc8847073a2d1c1fc8025162640648b281fd163e1bdc13c81ad167d0086002836a803b00143dc40198dae001400c83cf00921824002801d00320f3c3ea8021025e00b4017823d12420a4c68c8520805b00742c9802c80430f3ca21401d88fe179c0c9801d0faa0084019929e8043001400e80210032166414587b8804300842c98b648043001423f8019079e179c2828021012a16640188193253e0124019c00501bd00c60028505004200641e78095003a510c017c59908fe179c09782f1253e13f411e83bd28fe039499c4021803a0084282802d800a164400c83cf288604bc94281d100461ccc9e485030eda37ac3dc4023800a11fc503928508b611c468c84b280430014282847f0bce007409880df130a129c256401d800a00641e7804880332d3400c800516de2ddc00382a90d8e073459482a3163e033c0c783b90e3e08fc066828922de515200cc0050c12073c589864516ea178c9728b6f250a2cd41548b290dca08fc0f780a70d96158c29040158fe20122005cb3f122a2d92004d3650e46185436b81cf0efa0dc425d85d0800f00145b7880516e9001615286090032001c00285eb023218944a4800b0c1200140e7800707b600740e5826b061217ac08c80d1148e21bc416885b0c0618942bc80190d1e04fc29886c90042005415587290e120de4011854908220024015840f0cf201343b240098af2001c042823300120612011c00707b609ac27a802303ea34e2011c4f5148e492c45b83d31a7100560028007039617ac08c8015003100863048005039e001c0e585eb0232034400c868f02c6066429886c9020a4d240d381390556020415f80432ab618d200ec609000e17ac08c81cb003214c4364867f153e02d41d086d901b61c2200ac2ab0db1002e30481cb032217ac00383db08fe4a349ac891108421cac287816108b60b2432c84b2800b0014157801500161824053800f003207440de813f000e14c41ed8157082602bc01f8477023a0aac00e8c4f0716021407685fa801718240028015001e006415781d1037a001c29883db082600fc0e083eb001612cc3af928c8017079c00585210c120abc00580070db600640e881bd08b61cca00ec6090032001c29889070a41002e3048005002a003c00c82af03a206f409f80070a621b241ed87450042241c266810525e209f40058053067e00bc19e82cd04760aac2bc832502ae104c27c8c4f0de6011400e9051022e1a1c20b4021800a005400782af0c1200640e881bd000e14c41ed82b90826008408e80231fed0086304800707b614c4103401d800e0f6c0ab85db0825005600c82af03a206f42c08006800b0abc30481030032001c2b889490cfe031c3bf85310d921d14068801505d600749788021004600b4828903509ba05dc4988f35254208ac97b8004805b182433f80c70efe001c298874500621374016892f12664c0c47b8033006e01a401a84eb08b603c479840379fc205dc79240359e6605dc81940338682118c7f18069207d00c600386c9206e0ce40bb8f37043e118c032402d8082001c3a284dd0cc224c493d84e7023a04845d385d70e5e4cb2011c0070d921d147ed8ff91fea1374497893726064dd40348ff308c6116c79380371fe1008617580c7191e313469c8bbb07da34c411f85dd03823fd424a81a2803b18240038091003215c40b28013002a07444a481030cfe14c4364801d0eca1b7437782530046002c01040238fa6294a010c609002a001c2b881030032252433f80c70a62039c0a680bd00420b7418e8123003e14f2010cfdb1fea03c4793401d8c12001c04880190ae205940e881bf28861dfc2bc867f018e1f4c2f485310d920f6c3af82910f322004160835b12ea09cc19484bf0432008400e8f371ff205dc81b401d800e024401787450d0e00747938f2f1e560b5420b402189f227147fe401d8d0e182400c813f000e14c43a284dd125e4c0c00e822d09510076003814d010e05dc2728ff2802b1824003857101a2510c081877f0af200644a4867f018e1f4c3ed85e9027e14c436483db0e8a0ccc00a87650f322004160817904661c6c18d834506f225d418184bf0056556c017801d09f204943fa87a5004213744978933125225e435483d3116e) (ReplayFast.packedGroup 6 0x11600d859101be03f40258341210a243c0018f591f721d4c09e400d88fe12cc92d8733253e014421181948013000400d85910faa1f4c2e487d901aa55543c286a301be0114150800902a212cc02787c908be5292004c0fd018e0bac70c40018036164400485c50faa1f4c1b0837506e6000406a804d001a056c07e80471c3209d406e40098036188c2c8804b001201e403e80fd01be01d203ec47f0966496c04c805112fa12ea03cc6230b2206440e5804d069251fc6498127005e160a03ac00900ea1b1c07a802c80eb006c2c8804b00ea02c40e8803301d901d60e6815b28fe324c9e486cb1e6a04d40f49527008d00260049285178a013415181d0809b073c8b280b08013006c2c885570abe01e441e8009001a03f406f804d00f2188c0de80a101ad01364428de6801b179c04f925b02b60352004c0790036157c41e85610aae16440258277250a03a4070800902ba013410983c9001a027c2598405075d003600d85910aae157c03c883d04ee03a4004856100960f040aa80fd01be01d495f8341001a441425b8f59022e0a7c03e4075803616442ab855f00f220f413b80e9001215840259285009a0f040158221282e05fc03a81cf0d8e0a840884075816245940e8404d820e192431e82a302be02c2004c539251e4d94049800901fa07a406f8fab0056041c34f843b1f09002604f800901a9006e02586d7009a02040ac8cb7093a01d4151801a81031b5c02685f70bd2107c2c0950b07760a5400dc04d0b02107c2d0807501021b5c0ad85f70bd2011c0de950b0bd6012c00d80950292324c2b6805b138619d440d810e81034a14423895880eb107c2d08581037a4f5a026c11f0dae03f402585f70bd217ac023804d067a545c8a480030c22017424b8030809b1b5c2fb85e9008e17ac026842701fa012c42093070bea01743a88bda809b1b5c025812d1082061a025c7230e421794025847f0dae013406a944301ae020c27b89e709f601d408a80d90d4620d437c80b1047a00b203ac5210e0e161c1f880b90bf20202026c04b0dae1c840e681cf00ea1484026942b0b4501d625d87330e0e4c8c154954e809b1b2c15480ab019e1cf4923870680971c8407e807501be012c32281cf250a11ac02381cd009a01745be808f17310136390807500961914023804d039e049c154808c811f180c062408d81fa031c02090530ea64142026c1cf00620094047404b8e4201d406f80fd0096073c026805300b200a4018805d011a023e0e6803c811b0184047404d8e4201d402580df01fa0734026808d18222df4084891501a60e145ff408d8c06031464d8b99011a0aa4616404d995a305c6d286050189012e06f81cd009a073c02580171ae60a840468c648097037c0258c1116fa02341508bee8097037c07e804b17da360404682a118f102361c480d280970f9c438884f05420bac025404d807a016402683e710da214415081cf029600c203ac097250a02c448a80d10e4201d40778125011a0ecc01b40c1818200a2077c721250a02c448a8075039603dc06f84bd06fe03bc06980c081df03bc0994075824204940e580df00e904866988d5101fa0ee414f8c4d01be291c02f84c5009502de1ea8052812f1c8406f80fd288600b404b80b6820b30440468cd8816f074407680fb122a01d407b8105009601743e5802880eb00ec5dd8d511a6201d405b4105909e22f4425885101ee01ec1bf83e1017a0f4a07bc811006103b60a6804700ba04146a78121009d025e2f285f701be072c076813b016203dc0938f6903aa025a07bc163078a03dc18c8883012d04ee07a8271027503b606881470416049432981288123033404840e393e64a0a051c50d0fa60a1407688350842140c07193c880fb01047dd8fbf05b601f200dd4370145001e7148006800b001c002801a817f001405f800682a31494003414f800a0db20a6c0050729052e00281c48293001429f80068267001409940a9800a02a20a0c3df000d04f600283968273001420c413786ae001a05bc0b7000d04c630482548257126c0034129800a1f4204bc005012d049e00283b0824b00140934123800a19a2090c507000d047e00287bc823718241bd4119800a132a08ac005100d044600282de821b199c003410b87de001a084c0050625041e00281ec820b0fa40034103800a122a080c0050ee503f6002820881f300143bb40f7800a182418540f38c2e001a078cead000d03be002839281db001417b40e784b6001a045c0050115039600281fc81bf0c4400340dd94c6001a06dc005020d0356002820e81a7053c00340cf800a1f8a064c7b3000d03165c280068177123400340b1800a0ada057c1b7000d02b60028a288157001455340a5800a182426f40a3800a22fa04ec6091ef1026e4ee8006813318244e74095800a4d1a048ce25000d023e07b80068113177c003408789b2001a041c609146102060028d1880fb001441d407ba88e001a03bc609058501ae304835480d338ac00340678c124d5a032c60925f1018e056800680c30354003405f8162001a02ec0af000d016e271800680b300146db4057800a3482029c0051971013e0028db4809b00146ce404b81fa001a024c0f9000d01160028742808700143894041800a1c5201fc0051b1d00f60028c22807700146a54037800a33b201ac00518e1))) (q (ReplayFast.packedGroup 6 0x36001800522ca37ac33b85e90bee510c02580010b32003421084ef02361db4071400d800a072c00185e90bee00041d0877b02c6012c2cc944322ca37ac005820b250a001c05a806d0cee03442bc802b013a0214021800d08f6003c3c4876b13760d140829113223a444472b81851cb244542a18541092605d2007c99713e64cb41f88066801b17a4032956d132d002e2f4847f140e019441a893b0145001e00080d1000617a400281cb1812180c01d8deb0ef2459436e83a11a62016c0039285053e354462680a50772017c0484007809634e42ec803b00b600040688c8f00420ed40538e2f02261c22002c00101a2000c2f485f7009600145dd8d39007613d42ee8007013634c43a381c100b6218c1f588fd09aa03fc3bc868d018d001e0028bbb009634e42ee800101a213d40c580030bd217dc0e885990912002c3868d51189a16543e6860100c6558c36e81c110be21940f788e71126090412188ad04ae097a002c0030bd217dc0e8800101a2012c2cc800500161c3407b85952a5a1b74006803f00b20eb4003400daa5a03dc025880d070e364c0958c790ef217740f784a506a21c746794005800617a40e8800101a2012c00280291ae22f3c060880d0342326c6c08d0707520be4054871d19b1001600181d1000a03dc07d92850059001600185e90bee074400080d10af2012c03d837f10c6216c0029285178a04fc1268007101a0e1c35c8cf2800f012c01f86c1006d001602e837f00060004068804b000a00fc029833107521de438e84a5006d0016001807b10a222e41bf83a710c623f402e85e103a20004068804b00b62034002882f07521c74003814f1b2631e43888cf2800f03ec17c8c3c800b000c2f485f70af2012c65280b709ea230407d83eb018e03fa001c001001e012c00185eb039617dc2bc8599039e02c40808129250a13d40c68603000e1e848a8831925060e9407c80050e36291c167808b0f52122423f802310da21c43c2889d019a003440980bb1975003605892850002003c025810109ea323c6a78289050e091c72e824500de11f446a84e4800f13d46c492e307560502002c04b000617ac0e78101008e176405892850002003c0e58129028e180c0c684f50faa17dc2bc819102c603e42b290af059e022c6e194c110ea104402d81030f4239848a885af005a11ec0fc80d70f0a03349e480af0a06029c08c879c8007000c0e8800301624a140a6804b02021774000800f0016011c003800510c604e401d804f00a623f419881a103e2036c02b87110069002e4c281930dae00cc09784ad0ee24572002c003016226143d080cb0e761cdc9428001001e012c080857f029a0f2c27a811d0032017400382b300b6021442f886510c6240c42788f110b6012406684ad027e4cd42a582a70306169c2088333011213a46a78dcd1371000e00181cd0002003c025800b000a11b4000800f0afe0424301801102861e846dc8575071a237467983311a4a1de403f82fa800b012c22c40038002003c02592b9250a1e840e680050006011c2f3847f0dae15e400680111b22329407882a918c100460a386031b120d1c0cf400d8002003c0258c15184a2fdc08e85dd0aea0e345ff833100ee0d0c3bc87dd1da204dc5f740038002003c94292b90f420014001800d17ee20bc1548bee801b0004007804b0c06051c0438ca519760e340cf400580962e645ed832116f9000e01880250079000600d85910096000400180050246045439e400588fe179c2c8800d0a4200441388004802303540ad87850f2e078c100400d88fe16441a79143096201540098011005e0034013402fa20a171417f813101be0722013c34f08fe179c2c882f101be00e2006c19300d2510c15180ea800b11fc2f385910a420014117802b05e2037c20d40058a4211fc2f38099032202e41f8929e8007000400d8591009603f4a8b80df000617ac0c881cb039e0354002800d074237ac33b8027024a00bc09f8145029e010454482671e8a0294030829f016e323a020c5eb005602741088071135a06ea017c3a10bd61644017802b00e610fa017c5910abe2a240ef40278b2217ac00281cf0322211c072839d0dee06b403580b30c72046a006c01b0b2200040018005039e072c025951701fa011c05881010252211c1be82b301f205148904005820e01b405640038002006c2c8804b2a2e00340e8802f0006009c08a802a800700bc00180010036001400681d101f6510c3e9859101be03f4025855f084615742128267042e2d541f1814e805f000c000801b000a00340e880fb0b22012ca8b80fd144e01440208237005e030a020c09b01ee203402e8d80805f17a400d944300021bdc3e985390096157c211855d084a099c4e98217035a265c5aa8205068a26ec3b391150b3a464a006c0010036002615480048007006c2c880fd01be03b400082a90081000600d8591009600040c881cb039e4594026812901aa211c093802f01f20df407e814508a6022a000c01b0c4600042c8804b0012003406f80450006289c19a805100ea011c36380f50f3202f405f407580a203f402582d305da01d45ed8cdd00ba1e6482090530dc6228203ac04b05da0acc08691df174e1b8c3cc84f080a3012c014803f021a00c2001c0fd0096000c7ce805100520acc01f40518e921d4c7de81151f71) (q (ReplayFast.packedGroup 3 0x1c34000800917b62df45f68b8909ea051c1dc8adb0fe6032400a40098002001400180070e1a168c3bc81cd0096002460a881d17dd002600080050006001c38685a30ef21b1c36e86450bd217dc2bc804b0012364c63083e710da2144073801c801313d400f84d48003001400180070e1a19140e680010096305c6d280171b0a319430285dd01e60a8c6564007800a000c2f481cf0bee002436340058096000400185e90bee16642bc80d1288600140e591651bd619dc005806d016a001c00681250c06051caab886f10b620b400784f50a921044015809d010a010c0c081131416029c14f810b016d003e02583bf007d) (ReplayFast.packedGroup 0 0x4b000617a42fb8579000a073c0e68645000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38572 : (runProg 6 (evenMask 217) (s38572,get4 s38572 0) p38572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3261 u128 128),Z6919,(R u1 Z3 1)⟩,⟨Z926,Z4326,Z7776,Z926⟩,⟨Z1755,Z5246,Z1755,Z1755⟩,⟨(R u45 Z2394 45),Z6024,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3496,Z7085,(R u65 Z129 65)⟩,⟨Z1167,Z4551,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5521,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),(R Z6372 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3715,Z7314,(R u1 Z408 1)⟩,⟨Z1359,Z4730,Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z5665,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2774,Z6644,Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z3991 u72 72),(R Z7543 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5091,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2249 12),(R (R Z5815 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2970 u60 60),Z6807,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3320,Z6954,(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4362,(R Z7808 u104 104),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z1797 103),Z5306,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u80 Z2468 80),Z6084,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z7165,(R u65 Z233 65)⟩,⟨(R u88 Z1229 88),Z4594,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1947,Z5566,Z1947,Z1947⟩,⟨(R u113 Z2612 113),Z6500,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3760,(R Z7354 u104 104),(R u12 Z475 12)⟩,⟨Z1404,(R Z4799 u72 72),Z1404,Z1404⟩,⟨Z2174,(R (R Z5702 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2802,Z6696,Z2802,Z2802⟩⟩,⟨⟨(R Z695 u16 16),(R Z4043 u72 72),(R Z7608 u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5117,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2298 45),Z5859,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,Z6842,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R Z6993 u104 104),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),Z4415,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6208,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3619,Z7238,(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z4656,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2016 103),(R (R Z5595 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u84 Z2664 84),Z6541,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u12 Z513 12),Z3821,Z7386,(R u12 Z513 12)⟩,⟨(R u84 Z1444 84),(R Z4838 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2203,(R (R Z5740 u60 60) u124 124),Z2203,Z2203⟩,⟨(R u103 Z2833 103),Z6732,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z757 80),Z4155,(R Z7705 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),Z5148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2321 109),Z5958,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),(R Z6861 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7020,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z4515,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R (R Z5491 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2525 49),(R Z6263 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3656,(R Z7267 u104 104),(R u103 Z342 103)⟩,⟨Z1336,Z4703,Z1336,Z1336⟩,⟨Z2045,(R (R Z5640 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2744,Z6588,Z2744,Z2744⟩⟩,⟨⟨(R Z560 u76 76),Z3861,Z7516,(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R Z4875 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2225,Z5782,Z2225,Z2225⟩,⟨(R u88 Z2873 88),Z6766,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4203,(R Z7745 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2338 45),Z5994,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3183,Z6890,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3268 64),(R Z6924 u104 104),(R u1 Z11 1)⟩,⟨(R Z957 u20 20),Z4335,Z7782,(R Z957 u20 20)⟩,⟨Z1760,(R (R Z5265 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6059,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3503,Z7089,(R u12 Z152 12)⟩,⟨(R Z1172 u24 24),Z4563,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3721,Z7322,(R u65 Z441 65)⟩,⟨Z1369,(R Z4756 u72 72),Z1369,Z1369⟩,⟨Z2151,Z5678,Z2151,Z2151⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨Z618,(R Z4007 u72 72),Z7552,Z618⟩,⟨(R u29 Z1508 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2260 12),Z5843,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2979,Z6813,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z6960,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4379,Z7818,(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 Z1810 103),Z5425,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2491 49),Z6128,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z250,Z3575,Z7183,Z250⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4603,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1956,Z5571,Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6512,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,Z3765,(R Z7362 u104 104),Z495⟩,⟨Z1408,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1408,Z1408⟩,⟨Z2178,(R (R Z5714 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2815,Z6715,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z710 80),Z4130,Z7625,(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5125,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2304 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3019,Z6846,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,Z7002,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4432,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z5458,Z1832,Z1832⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z298,Z3635,Z7243,Z298⟩,⟨(R u93 Z1299 93),Z4667,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),(R (R Z5605 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u84 Z2673 84),Z6548,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 Z521 12),Z3830,Z7490,(R u12 Z521 12)⟩,⟨(R u29 Z1469 29),(R Z4852 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨(R u64 Z2842 64),Z6743,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4171,(R Z7710 u104 104),(R u80 Z806 80)⟩,⟨(R u93 Z1594 93),Z5158,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2325 109),Z5966,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z6867,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,Z7037,(R u1 Z101 1)⟩,⟨Z1131,Z4531,Z1131,Z1131⟩,⟨Z1859,Z5499,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6276,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3665,Z7275,(R u103 Z346 103)⟩,⟨Z1343,(R (R Z4712 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2050,Z5645,Z2050,Z2050⟩,⟨Z2754,(R Z6610 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z564,Z3874,Z7522,Z564⟩,⟨(R u93 Z1492 93),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2233,(R (R Z5786 u60 60) u124 124),Z2233,Z2233⟩,⟨(R u49 Z2895 49),(R Z6771 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4215,Z7750,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2358 109),Z6001,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z6901,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3278 64),Z6930,(R u65 Z19 65)⟩,⟨Z962,Z4351,(R Z7797 u104 104),Z962⟩,⟨Z1765,(R (R Z5282 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u109 Z2420 109),Z6064,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3528,Z7101,(R u84 Z183 84)⟩,⟨(R u88 Z1180 88),Z4576,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨(R u49 Z2588 49),Z6424,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3733,Z7343,Z455⟩,⟨Z1383,(R Z4764 u72 72),Z1383,Z1383⟩,⟨Z2159,(R (R Z5690 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2782,Z6676,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4023 u72 72),Z7578,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,(R (R Z5850 u60 60) u124 124),Z2273,Z2273⟩,⟨Z2991,(R Z6831 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z6982,(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),Z4401,Z7834,(R u84 Z1031 84)⟩,⟨Z1820,Z5432,Z1820,Z1820⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z263,Z3595,Z7205,Z263⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4608,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1969,Z5577,Z1969,Z1969⟩,⟨(R Z2649 u60 60),Z6524,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z505,Z3794,Z7368,Z505⟩,⟨Z1412,(R Z4821 u72 72),Z1412,Z1412⟩,⟨Z2182,(R (R Z5722 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u103 Z2821 103),Z6721,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z722,Z4135,Z7692,Z722⟩,⟨(R u29 Z1565 29),Z5138,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3037,Z6851,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,(R Z7010 u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4454,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,Z5463,Z1836,Z1836⟩,⟨(R u113 Z2516 113),Z6238,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z305,Z3642,Z7251,Z305⟩,⟨Z1315,Z4687,Z1315,Z1315⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5614 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2708 113),(R Z6570 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,Z3847,Z7494,Z550⟩,⟨(R u29 Z1474 29),(R Z4858 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2215,(R (R Z5751 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u64 Z2848 64),Z6751,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4178 u60 60) u124 124),Z7734,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u64 Z1613 64),Z5163,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6872,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z7054,(R u65 Z115 65)⟩,⟨(R u88 Z1137 88),Z4539,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1866 u104 104),(R (R Z5503 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z3675,Z7285,Z360⟩,⟨Z1350,Z4718,Z1350,Z1350⟩,⟨(R Z2055 u39 39),(R (R Z5650 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2763,(R Z6622 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z573 12),Z3879,(R Z7531 u104 104),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),(R Z4899 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2238,(R (R Z5799 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6777,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z904 u20 20),Z4239,Z7757,(R Z904 u20 20)⟩,⟨Z1733,Z5222,Z1733,Z1733⟩,⟨(R u109 Z2362 109),Z6008,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,Z6907,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R Z3290 u60 60) 64),Z6950,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4356,(R Z7803 u104 104),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1788 u39 39),Z5302,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2424 109),(R Z6072 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,Z7139,(R u65 Z221 65)⟩,⟨Z1190,Z4584,Z1190,Z1190⟩,⟨Z1940,Z5554,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z465,Z3741,Z7347,Z465⟩,⟨Z1394,(R Z4772 u72 72),Z1394,Z1394⟩,⟨Z2164,Z5698,Z2164,Z2164⟩,⟨Z2786,Z6682,Z2786,Z2786⟩⟩,⟨⟨Z671,(R Z4035 u72 72),Z7591,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5855,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6837,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,Z6987,(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z4407,Z7844,(R u84 Z1035 84)⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨(R u49 Z2502 49),Z6192,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z282,Z3615,Z7209,Z282⟩,⟨(R u29 Z1261 29),Z4615,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1974 u104 104),(R (R Z5581 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6536,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z3800,(R Z7375 u104 104),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),(R Z4825 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2189,(R (R Z5735 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u103 Z2829 103),Z6726,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z747 u16 16),Z4147,Z7699,(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5144,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2317 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R Z6857 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z87,Z3433,(R Z7014 u104 104),Z87⟩,⟨Z1114,Z4491,Z1114,Z1114⟩,⟨Z1843,Z5476,Z1843,Z1843⟩,⟨(R u113 Z2521 113),Z6251,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3651,Z7259,(R Z323 u39 39)⟩,⟨Z1323,Z4696,Z1323,Z1323⟩,⟨Z2041,(R (R Z5622 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u113 Z2720 113),Z6578,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z556,Z3854,Z7512,Z556⟩,⟨(R u93 Z1484 93),(R Z4866 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2220,(R (R Z5776 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u64 Z2857 64),(R Z6756 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4184,Z7739,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5174,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2334 45),Z5989,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6879,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z7062,(R u65 Z125 65)⟩,⟨Z1160,Z4546,Z1160,Z1160⟩,⟨(R Z1870 u104 104),(R (R Z5507 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2554 113),Z6362,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3707,Z7310,(R (R Z377 u16 16) u24 24)⟩,⟨Z1355,(R (R Z4724 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z5658,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2770,Z6633,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z580 12),Z3889,(R Z7539 u104 104),(R u12 Z580 12)⟩,⟨Z1500,(R Z4903 u72 72),Z1500,Z1500⟩,⟨Z2242,(R (R Z5808 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2946,(R Z6798 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z920 84),Z4247,(R Z7770 u104 104),(R u84 Z920 84)⟩,⟨Z1749,Z5234,Z1749,Z1749⟩,⟨Z2382,Z6016,Z2382,Z2382⟩,⟨Z3255,Z6911,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z6921,(R u1 Z4 1)⟩,⟨Z934,Z4331,Z7777,Z934⟩,⟨Z1756,Z5249,Z1756,Z1756⟩,⟨(R u45 Z2395 45),Z6030,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3498,Z7086,(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),Z4554,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),Z5526,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,Z6378,Z2575,Z2575⟩⟩,⟨⟨Z429,Z3716,Z7316,Z429⟩,⟨Z1360,Z4731,Z1360,Z1360⟩,⟨Z2133,(R (R Z5669 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2775,Z6648,Z2775,Z2775⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z3992 u72 72),(R Z7544 u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2251 12),Z5839,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2971,Z6809,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,Z6955,(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),Z4364,(R Z7809 u104 104),(R u84 Z1023 84)⟩,⟨(R u103 Z1798 103),(R (R Z5307 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u80 Z2474 80),Z6088,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3566,Z7174,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4595,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1948,Z5567,Z1948,Z1948⟩,⟨(R u113 Z2613 113),(R Z6502 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3761,Z7356,Z478⟩,⟨Z1405,(R Z4801 u72 72),Z1405,Z1405⟩,⟨Z2175,(R (R Z5705 u60 60) u124 124),Z2175,Z2175⟩,⟨(R Z2808 u39 39),Z6704,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z696,(R Z4047 u72 72),Z7618,Z696⟩,⟨Z1552,Z5118,Z1552,Z1552⟩,⟨(R u45 Z2299 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3011,Z6843,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,Z6994,(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),Z4418,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1829,(R (R Z5451 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3620,Z7239,(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),Z4658,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2019 103),Z5598,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2666,Z6543,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z516 12),Z3823,Z7390,(R u12 Z516 12)⟩,⟨(R u84 Z1450 84),(R Z4839 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2206,Z5741,Z2206,Z2206⟩,⟨Z2835,Z6737,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z758 80),Z4163,(R Z7706 u104 104),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z5150,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2322 109),Z5960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3048 u124 124),Z6863,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,Z7023,(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z4516,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1853,Z5494,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z6264 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3658,(R Z7269 u104 104),Z343⟩,⟨Z1337,Z4707,Z1337,Z1337⟩,⟨Z2046,Z5642,Z2046,Z2046⟩,⟨Z2748,Z6596,Z2748,Z2748⟩⟩,⟨⟨(R Z561 u76 76),Z3866,Z7518,(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),(R Z4885 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,(R (R Z5783 u60 60) u124 124),Z2229,Z2229⟩,⟨(R u88 Z2879 88),Z6768,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4207,(R Z7746 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2339 45),Z5996,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,Z6891,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3272 64),Z6925,(R u1 Z12 1)⟩,⟨(R Z958 u20 20),Z4336,Z7784,(R Z958 u20 20)⟩,⟨Z1761,Z5271,Z1761,Z1761⟩,⟨(R u109 Z2411 109),Z6060,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3505,Z7091,(R u12 Z159 12)⟩,⟨(R Z1173 u24 24),Z4564,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1925,Z5533,Z1925,Z1925⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,Z7323,(R u65 Z446 65)⟩,⟨Z1374,(R Z4758 u72 72),Z1374,Z1374⟩,⟨Z2156,Z5679,Z2156,Z2156⟩,⟨Z2779,Z6666,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4011 u72 72),Z7553,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),Z5100,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2263 u60 60),(R (R Z5844 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2982,Z6814,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R Z6963 u104 104),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4382,Z7821,(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R u49 Z2492 49),(R Z6138 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z256,Z3589,Z7186,Z256⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4604,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1957,Z5573,Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z6514,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,Z3773,Z7364,Z502⟩,⟨Z1409,(R Z4811 u72 72),Z1409,Z1409⟩,⟨Z2179,Z5716,Z2179,Z2179⟩,⟨(R u103 Z2816 103),Z6717,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z711 80),Z4131,Z7688,(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),Z5128,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),Z5864,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),(R Z6848 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,Z7003,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4435,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z5460,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6220,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3637,Z7245,(R Z299 u72 72)⟩,⟨Z1304,Z4671,Z1304,Z1304⟩,⟨(R u103 Z2023 103),Z5606,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2675 u124 124),Z6550,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z3842,Z7491,(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),(R Z4855 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,(R (R Z5747 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2843,Z6746,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z807 80),Z4172,Z7721,(R u80 Z807 80)⟩,⟨(R u93 Z1595 93),Z5159,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2326 109),Z5968,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6869,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,Z7039,(R u1 Z102 1)⟩,⟨(R u88 Z1133 88),Z4534,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1860,(R (R Z5500 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6280,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3671,Z7278,(R Z347 u72 72)⟩,⟨Z1345,Z4714,Z1345,Z1345⟩,⟨(R Z2051 u39 39),Z5646,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2755,(R Z6612 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z567 12),Z3875,(R Z7523 u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,(R (R Z5787 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6773,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4231,Z7752,Z883⟩,⟨Z1712,(R (R Z5190 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2359 109),Z6002,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),Z6903,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3279 64),Z6946,(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z4352,(R Z7798 u104 104),(R u84 Z967 84)⟩,⟨Z1773,Z5292,Z1773,Z1773⟩,⟨(R u109 Z2421 109),Z6065,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3531,(R Z7120 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1181 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1935,Z5545,Z1935,Z1935⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3735,Z7344,Z459⟩,⟨Z1390,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1390,Z1390⟩,⟨Z2160,Z5694,Z2160,Z2160⟩,⟨Z2783,Z6678,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4027 u72 72),(R Z7580 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5108,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2279,(R (R Z5851 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2992,Z6832,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z6983,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4402,Z7835,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨(R u49 Z2497 49),Z6170,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3596,Z7206,Z267⟩,⟨Z1254,(R (R Z4610 u60 60) u124 124),Z1254,Z1254⟩,⟨(R Z1971 u104 104),(R (R Z5578 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6528,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3795,(R Z7371 u104 104),(R Z506 u76 76)⟩,⟨Z1413,(R Z4822 u72 72),Z1413,Z1413⟩,⟨Z2184,Z5723,Z2184,Z2184⟩,⟨Z2822,Z6722,Z2822,Z2822⟩⟩,⟨⟨Z724,Z4138,Z7693,Z724⟩,⟨(R u29 Z1566 29),Z5139,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2314 109),Z5868,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,Z6853,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,(R Z7011 u104 104),(R u65 Z69 65)⟩,⟨Z1091,(R (R Z4458 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1837,(R (R Z5470 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6240,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z306,Z3644,Z7255,Z306⟩,⟨Z1316,Z4691,Z1316,Z1316⟩,⟨(R (R u103 Z2027 103) u104 104),Z5618,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6572 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,Z3848,Z7495,Z551⟩,⟨(R u29 Z1476 29),(R Z4859 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2217,(R (R Z5758 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u64 Z2851 64),Z6753,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4179 u60 60) u124 124),Z7735,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5164,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2331 45),Z5980,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6874,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7057,(R u65 Z116 65)⟩,⟨Z1140,(R (R Z4542 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1867 u104 104),Z5504,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2551 113),Z6352,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3679,Z7288,Z366⟩,⟨Z1352,Z4719,Z1352,Z1352⟩,⟨Z2083,(R (R Z5651 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2764,(R Z6624 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z574 12),Z3880,Z7532,(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),(R Z4900 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2239,(R (R Z5804 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4242 u60 60) u124 124),Z7760,(R Z906 u20 20)⟩,⟨Z1735,Z5228,Z1735,Z1735⟩,⟨(R u109 Z2363 109),Z6010,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3216 64),Z6908,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z6951 u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R (R Z4358 u60 60) u124 124),(R Z7804 u104 104),(R u84 Z1018 84)⟩,⟨Z1789,Z5303,Z1789,Z1789⟩,⟨Z2435,Z6073,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3538,(R Z7147 u104 104),(R u65 Z226 65)⟩,⟨Z1193,Z4586,Z1193,Z1193⟩,⟨Z1943,(R (R Z5556 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3756,Z7348,(R u12 Z471 12)⟩,⟨Z1396,(R Z4774 u72 72),Z1396,Z1396⟩,⟨Z2165,(R (R Z5699 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2787,Z6683,Z2787,Z2787⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z7597 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),Z5113,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5856,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6839,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z6988,(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),(R (R Z4410 u60 60) u124 124),Z7846,(R u84 Z1039 84)⟩,⟨Z1825,Z5439,Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z6193,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3616,Z7211,Z290⟩,⟨(R u29 Z1266 29),Z4616,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1975,(R (R Z5584 u60 60) u124 124),Z1975,Z1975⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6537 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z510,Z3811,Z7381,Z510⟩,⟨(R u12 Z1425 12),(R Z4827 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2197,Z5737,Z2197,Z2197⟩,⟨(R u103 Z2830 103),Z6727,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z748 u16 16),Z4151,Z7700,(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2318 109),Z5935,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,(R Z6858 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z7016,Z88⟩,⟨(R Z1116 u24 24),Z4494,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1846,(R (R Z5478 u60 60) u124 124),Z1846,Z1846⟩,⟨Z2522,Z6252,Z2522,Z2522⟩⟩,⟨⟨(R Z326 u39 39),Z3652,Z7260,(R Z326 u39 39)⟩,⟨Z1327,(R (R Z4698 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2042,Z5623,Z2042,Z2042⟩,⟨Z2731,Z6580,Z2731,Z2731⟩⟩,⟨⟨Z557,Z3855,Z7513,Z557⟩,⟨(R u93 Z1485 93),(R Z4871 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2222,Z5778,Z2222,Z2222⟩,⟨(R Z2863 u24 24),Z6758,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4186,(R Z7741 u104 104),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5175 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2335 45),Z5990,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,Z6884,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z7066,(R u65 Z126 65)⟩,⟨Z1161,Z4547,Z1161,Z1161⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u113 Z2555 113),Z6366,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3708,Z7311,(R (R Z378 u16 16) u24 24)⟩,⟨Z1356,(R (R Z4726 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2771,Z6634,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z581 12),(R Z3979 u72 72),(R Z7540 u104 104),(R u12 Z581 12)⟩,⟨(R u29 Z1501 29),Z5059,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2243,Z5810,Z2243,Z2243⟩,⟨Z2965,Z6800,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z922 84),Z4251,(R Z7771 u104 104),(R u84 Z922 84)⟩,⟨Z1750,Z5236,Z1750,Z1750⟩,⟨(R u45 Z2383 45),Z6018,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z6912,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3266 64),Z6922,(R u1 Z5 1)⟩,⟨Z936,Z4332,Z7779,Z936⟩,⟨Z1757,(R (R Z5255 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u45 Z2398 45),Z6052,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z141,Z3500,(R Z7087 u104 104),Z141⟩,⟨(R Z1170 u24 24),Z4555,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5527,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2576 49),Z6380,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,Z7317,(R u65 Z434 65)⟩,⟨Z1362,(R Z4754 u72 72),Z1362,Z1362⟩,⟨Z2136,Z5674,Z2136,Z2136⟩,⟨Z2776,Z6654,Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z3998 u72 72),Z7546,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1506 29),Z5097,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u12 Z2255 12),(R (R Z5840 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2972 u60 60),(R Z6810 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z6956,(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),Z4366,(R Z7810 u104 104),(R u84 Z1024 84)⟩,⟨(R u103 Z1808 103),(R (R Z5310 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6092,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z244,Z3570,Z7178,Z244⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4599,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1949,(R (R Z5569 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2614 113),(R Z6504 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z3762,Z7357,Z491⟩,⟨Z1406,(R Z4803 u72 72),Z1406,Z1406⟩,⟨Z2176,(R (R Z5706 u60 60) u124 124),Z2176,Z2176⟩,⟨(R Z2810 u39 39),Z6713,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z708 80),Z4122,Z7619,(R u80 Z708 80)⟩,⟨Z1553,Z5122,Z1553,Z1553⟩,⟨(R u45 Z2302 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3016,Z6844,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,Z6995,(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),Z4419,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,Z5455,Z1830,Z1830⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3632,(R Z7240 u104 104),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),Z4659,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2020 103),Z5599,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u84 Z2667 84),Z6544,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u12 Z518 12),Z3824,Z7393,(R u12 Z518 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4843 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨Z2840,(R Z6740 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z760 80),Z4167,(R Z7707 u104 104),(R u80 Z760 80)⟩,⟨(R u93 Z1592 93),Z5153,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2323 109),Z5962,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3049 u124 124),Z6864,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3455,Z7025,(R u1 Z99 1)⟩,⟨(R u88 Z1124 88),Z4519,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,(R (R Z5496 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3660,(R Z7270 u104 104),(R u103 Z344 103)⟩,⟨Z1341,(R (R Z4710 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2048,Z5643,Z2048,Z2048⟩,⟨Z2749,(R Z6606 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z562 u76 76),Z3868,Z7519,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,Z5784,Z2230,Z2230⟩,⟨(R (R Z2887 u104 104) u128 128),Z6769,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4211,Z7748,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2356 109),(R Z5998 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3202,Z6895,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3273 64),Z6926,(R u1 Z14 1)⟩,⟨(R Z959 u20 20),Z4347,Z7785,(R Z959 u20 20)⟩,⟨Z1762,(R (R Z5274 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u109 Z2412 109),Z6061,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3506,Z7092,(R Z164 u20 20)⟩,⟨(R u88 Z1177 88),Z4567,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,Z7326,(R u65 Z447 65)⟩,⟨Z1380,(R Z4761 u72 72),Z1380,Z1380⟩,⟨Z2157,Z5687,Z2157,Z2157⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4012 u72 72),Z7555,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),Z5101,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2269,Z5846,Z2269,Z2269⟩,⟨Z2989,Z6829,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,Z6964,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4384,Z7825,(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1818,(R (R Z5428 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2493 49),(R Z6140 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z261,Z3591,Z7202,Z261⟩,⟨(R u88 Z1242 88),Z4606,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1967,(R (R Z5574 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2626,Z6516,Z2626,Z2626⟩⟩,⟨⟨Z503,Z3774,Z7365,Z503⟩,⟨Z1410,(R Z4812 u72 72),Z1410,Z1410⟩,⟨Z2180,Z5718,Z2180,Z2180⟩,⟨Z2818,Z6718,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z712 80),Z4132,(R Z7689 u104 104),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5134,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2307 45),Z5865,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3023 u60 60),Z6849,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,Z7007,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4450,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z5461 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3639,Z7248,Z300⟩,⟨Z1307,Z4679,Z1307,Z1307⟩,⟨(R (R u103 Z2024 103) u104 104),Z5607,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2681,Z6552,Z2681,Z2681⟩⟩,⟨⟨Z524,Z3843,Z7492,Z524⟩,⟨(R u29 Z1472 29),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2213,Z5748,Z2213,Z2213⟩,⟨(R u64 Z2845 64),Z6748,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4174,Z7725,(R u80 Z813 80)⟩,⟨Z1604,Z5160,Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z5974,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6870,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R Z7045 u104 104),(R u1 Z103 1)⟩,⟨(R u88 Z1134 88),Z4535,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1864,Z5501,Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z6284,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z3672,Z7279,Z354⟩,⟨Z1347,Z4715,Z1347,Z1347⟩,⟨(R Z2052 u39 39),(R (R Z5647 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2757,(R Z6616 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z568 12),Z3876,Z7524,(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R Z4896 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2236,Z5788,Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z6774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z900,Z4235,Z7754,Z900⟩,⟨Z1723,(R (R Z5191 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u109 Z2360 109),Z6004,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u128 128),Z6904,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3280 64),Z6948,(R u65 Z21 65)⟩,⟨(R u84 Z971 84),Z4354,(R Z7800 u104 104),(R u84 Z971 84)⟩,⟨Z1774,(R (R Z5295 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6068,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3533,(R Z7129 u104 104),(R u1 Z195 1)⟩,⟨(R u88 Z1184 88),(R (R Z4580 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1936,(R (R Z5548 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3737,(R Z7345 u104 104),(R u12 Z460 12)⟩,⟨Z1391,(R Z4766 u72 72),Z1391,Z1391⟩,⟨Z2161,(R (R Z5695 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2784,Z6680,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4030 u72 72),Z7582,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5109,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2290 u76 76),Z5853,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2993 u124 124),Z6833,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R Z6984 u104 104),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4403,Z7838,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨(R u49 Z2499 49),Z6180,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z269,Z3613,(R Z7207 u104 104),Z269⟩,⟨(R u29 Z1255 29),(R (R Z4611 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1972 u104 104),Z5579,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2651 u20 20),Z6533,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z507 u76 76),Z3797,(R Z7372 u104 104),(R Z507 u76 76)⟩,⟨Z1414,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1414,Z1414⟩,⟨Z2185,Z5732,Z2185,Z2185⟩,⟨(R u103 Z2823 103),(R Z6723 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z745 u16 16),Z4139,Z7695,(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5141,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2315 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,Z6854,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3401,(R Z7012 u104 104),(R u65 Z70 65)⟩,⟨Z1095,(R (R Z4459 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1838,Z5474,Z1838,Z1838⟩,⟨(R u113 Z2518 113),Z6244,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3645,(R Z7257 u104 104),Z308⟩,⟨Z1321,Z4694,Z1321,Z1321⟩,⟨(R (R u103 Z2028 103) u104 104),Z5620,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2714 113),Z6573,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z554,Z3849,Z7496,Z554⟩,⟨(R u29 Z1477 29),(R Z4862 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2218,Z5770,Z2218,Z2218⟩,⟨Z2852,Z6754,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4182,Z7736,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5172,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2332 45),Z5986,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6875,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,Z7058,(R u65 Z117 65)⟩,⟨Z1146,(R (R Z4543 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1868,Z5505,Z1868,Z1868⟩,⟨(R u113 Z2552 113),Z6358,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3689,Z7307,(R (R Z374 u16 16) u24 24)⟩,⟨Z1353,(R (R Z4722 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5652,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2768,Z6629,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z575 12),Z3881,Z7533,(R u12 Z575 12)⟩,⟨(R u93 Z1498 93),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2240,Z5806,Z2240,Z2240⟩,⟨(R u113 Z2939 113),Z6795,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4243 u60 60) u124 124),Z7761,(R Z907 u20 20)⟩,⟨Z1736,Z5229,Z1736,Z1736⟩,⟨(R u109 Z2364 109),Z6012,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3218 64),(R Z6909 u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z6952,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4359 u60 60) u124 124),(R Z7805 u104 104),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1791 u39 39),(R (R Z5304 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u64 Z2452 64),Z6075,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,(R Z7150 u104 104),(R u65 Z227 65)⟩,⟨Z1200,Z4587,Z1200,Z1200⟩,⟨Z1945,Z5557,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3758,Z7351,(R u12 Z472 12)⟩,⟨Z1401,(R Z4779 u72 72),Z1401,Z1401⟩,⟨Z2166,Z5700,Z2166,Z2166⟩,⟨Z2791,Z6684,Z2791,Z2791⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4039 u60 60) u72 72) u124 124),(R Z7606 u104 104),(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),Z5114,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5857 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2997,(R Z6840 u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z6990,(R u1 Z42 1)⟩,⟨Z1042,(R (R Z4411 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1826,(R (R Z5440 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3617,Z7216,Z291⟩,⟨(R u29 Z1267 29),Z4619,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1976 u104 104),(R (R Z5585 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2660,(R Z6538 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R Z511 u76 76),Z3813,Z7383,(R Z511 u76 76)⟩,⟨Z1440,(R Z4831 u72 72),Z1440,Z1440⟩,⟨Z2198,Z5738,Z2198,Z2198⟩,⟨Z2831,Z6729,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z755 80),Z4152,Z7701,(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),Z5146,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),Z5954,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,(R Z6859 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,Z7017,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),(R (R Z4502 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5479,Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z340,Z3653,Z7263,Z340⟩,⟨Z1330,(R (R Z4699 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2043,(R (R Z5635 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2734,Z6582,Z2734,Z2734⟩⟩,⟨⟨Z558,Z3856,(R Z7514 u104 104),Z558⟩,⟨(R u93 Z1486 93),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,(R (R Z5780 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2867,Z6759,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4187,(R Z7742 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5176,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2336 45),Z5992,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3169 64),Z6885,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,Z7082,(R u65 Z127 65)⟩,⟨Z1165,Z4548,Z1165,Z1165⟩,⟨(R Z1894 u39 39),Z5516,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2556 113),Z6368,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3710,(R Z7312 u104 104),(R (R Z379 u16 16) u24 24)⟩,⟨Z1357,(R (R Z4727 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z5661,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2772,Z6636,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z585 12),(R Z3980 u72 72),(R Z7541 u104 104),(R u12 Z585 12)⟩,⟨(R u29 Z1502 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2244,(R (R Z5811 u60 60) u124 124),Z2244,Z2244⟩,⟨(R Z2968 u60 60),Z6801,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z923 84),Z4314,(R Z7773 u104 104),(R u84 Z923 84)⟩,⟨Z1751,Z5241,Z1751,Z1751⟩,⟨(R u45 Z2385 45),Z6020,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3259 u128 128),Z6915,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3267 64),Z6923,(R u1 Z7 1)⟩,⟨Z954,Z4334,Z7780,Z954⟩,⟨Z1759,Z5262,Z1759,Z1759⟩,⟨(R u109 Z2409 109),Z6057,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u12 Z146 12),Z3501,Z7088,(R u12 Z146 12)⟩,⟨(R Z1171 u24 24),Z4556,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5531,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2577 49),Z6382,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z7318,(R u65 Z440 65)⟩,⟨Z1368,(R Z4755 u72 72),Z1368,Z1368⟩,⟨Z2150,(R (R Z5677 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2777,Z6656,Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4003 u72 72),Z7547,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5098,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2257 12),Z5842,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2978,Z6812,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z6957,(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),Z4367,(R Z7813 u104 104),(R u84 Z1025 84)⟩,⟨(R u103 Z1809 103),(R (R Z5311 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3572,(R Z7180 u104 104),Z247⟩,⟨(R u88 Z1236 88),Z4602,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1950,Z5570,Z1950,Z1950⟩,⟨(R u113 Z2615 113),Z6508,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,Z3763,Z7360,Z492⟩,⟨Z1407,(R Z4809 u72 72),Z1407,Z1407⟩,⟨Z2177,Z5708,Z2177,Z2177⟩,⟨(R Z2813 u39 39),Z6714,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u80 Z709 80),Z4123,Z7621,(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),Z5862,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3018,Z6845,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R Z7001 u104 104),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4430,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3633,Z7242,(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),Z5601,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u84 Z2670 84),Z6546,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u12 Z519 12),Z3829,Z7395,(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2210,(R (R Z5744 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2841,Z6742,Z2841,Z2841⟩⟩,⟨⟨Z776,Z4170,(R Z7709 u104 104),Z776⟩,⟨(R u93 Z1593 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2324 109),Z5964,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3050 u124 124),Z6865,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,Z7029,(R u1 Z100 1)⟩,⟨(R u88 Z1125 88),Z4527,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1858,Z5498,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6274,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3661,Z7272,(R u103 Z345 103)⟩,⟨Z1342,(R (R Z4711 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2049,(R (R Z5644 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2750,(R Z6608 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z563 u76 76),Z3873,Z7520,(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R Z4887 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2231,Z5785,Z2231,Z2231⟩,⟨Z2893,Z6770,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4214,Z7749,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5187 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6000 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6899,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3274 64),Z6927,(R u1 Z18 1)⟩,⟨(R Z960 u20 20),Z4350,Z7789,(R Z960 u20 20)⟩,⟨Z1763,Z5279,Z1763,Z1763⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6062,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3527,Z7093,(R u84 Z177 84)⟩,⟨(R u88 Z1178 88),Z4575,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1930,(R (R Z5539 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u49 Z2587 49),(R Z6420 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,Z7330,(R u65 Z452 65)⟩,⟨Z1381,(R Z4763 u72 72),Z1381,Z1381⟩,⟨Z2158,Z5689,Z2158,Z2158⟩,⟨Z2781,Z6674,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4015 u72 72),Z7559,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z5102,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2270,(R (R Z5847 u60 60) u124 124),Z2270,Z2270⟩,⟨Z2990,Z6830,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z6965,Z35⟩,⟨(R u84 Z1030 84),Z4399,Z7833,(R u84 Z1030 84)⟩,⟨Z1819,Z5429,Z1819,Z1819⟩,⟨(R u49 Z2494 49),Z6144,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z262,Z3594,Z7204,Z262⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4607,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1968,Z5576,Z1968,Z1968⟩,⟨Z2628,Z6520,Z2628,Z2628⟩⟩,⟨⟨Z504,Z3793,Z7367,Z504⟩,⟨Z1411,(R Z4815 u72 72),Z1411,Z1411⟩,⟨Z2181,Z5721,Z2181,Z2181⟩,⟨(R u103 Z2819 103),Z6720,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z715,Z4134,Z7691,Z715⟩,⟨(R u29 Z1564 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3025,Z6850,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,(R Z7009 u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4451,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5462,Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z6228,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z303,Z3641,(R Z7249 u104 104),Z303⟩,⟨Z1309,(R (R Z4683 u60 60) u124 124),Z1309,Z1309⟩,⟨(R (R u103 Z2025 103) u104 104),Z5610,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3845,(R Z7493 u104 104),Z531⟩,⟨(R u29 Z1473 29),(R Z4857 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2214,(R (R Z5750 u60 60) u124 124),Z2214,Z2214⟩,⟨Z2846,Z6750,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z819 80),Z4175,(R Z7733 u104 104),(R u80 Z819 80)⟩,⟨Z1606,(R (R Z5162 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2329,Z5976,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6871,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,Z7047,(R u1 Z104 1)⟩,⟨(R u88 Z1135 88),Z4538,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1865 u104 104),Z5502,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3674,Z7281,Z357⟩,⟨Z1349,Z4716,Z1349,Z1349⟩,⟨(R Z2053 u39 39),Z5648,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2762,(R Z6620 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z569 12),Z3878,Z7525,(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2237,Z5797,Z2237,Z2237⟩,⟨(R u113 Z2928 113),Z6775,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z901,Z4238,Z7755,Z901⟩,⟨Z1729,(R (R Z5219 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2361 109),Z6006,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,Z6906,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3284 64),Z6949,(R u65 Z22 65)⟩,⟨Z988,Z4355,(R Z7801 u104 104),Z988⟩,⟨(R Z1786 u39 39),(R (R Z5300 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6070 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3534,Z7131,(R u1 Z207 1)⟩,⟨Z1186,Z4583,Z1186,Z1186⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3739,Z7346,(R u12 Z463 12)⟩,⟨Z1393,(R Z4767 u72 72),Z1393,Z1393⟩,⟨Z2162,Z5697,Z2162,Z2162⟩,⟨Z2785,Z6681,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4031 u72 72),(R Z7589 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5110,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5854 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z6834,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z6986,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4406,Z7840,(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1823,Z5437,Z1823,Z1823⟩,⟨(R u49 Z2500 49),Z6184,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z281,Z3614,Z7208,Z281⟩,⟨(R u29 Z1260 29),(R (R Z4612 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1973 u104 104),Z5580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6534,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z508 u76 76),Z3799,(R Z7374 u104 104),(R Z508 u76 76)⟩,⟨(R u12 Z1416 12),(R Z4824 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2187,Z5733,Z2187,Z2187⟩,⟨(R u103 Z2827 103),Z6725,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z746 u16 16),Z4143,(R Z7697 u104 104),(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),Z5142,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2316 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3042,(R Z6856 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R Z7013 u104 104),(R u65 Z71 65)⟩,⟨Z1112,Z4471,Z1112,Z1112⟩,⟨Z1840,Z5475,Z1840,Z1840⟩,⟨(R u113 Z2519 113),Z6249,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3649,Z7258,(R Z322 u39 39)⟩,⟨Z1322,Z4695,Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z5621,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2719 113),Z6576,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,Z3853,Z7498,Z555⟩,⟨(R u29 Z1483 29),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2219,(R (R Z5771 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u64 Z2854 64),Z6755,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4183,Z7738,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5173,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2333 45),Z5988,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6876,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z7059,(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4544 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z1869 u104 104),(R (R Z5506 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2553 113),Z6360,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3691,Z7309,(R Z375 u16 16)⟩,⟨Z1354,(R (R Z4723 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2769,Z6632,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z579 12),Z3885,Z7534,(R u12 Z579 12)⟩,⟨(R u93 Z1499 93),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2241,Z5807,Z2241,Z2241⟩,⟨Z2942,Z6796,Z2942,Z2942⟩⟩,⟨⟨Z908,Z4246,(R Z7769 u104 104),Z908⟩,⟨Z1737,(R (R Z5232 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 Z2365 109),Z6014,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3237,Z6910,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z6953,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4360 u60 60) u124 124),(R Z7806 u104 104),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u103 Z1796 103),Z5305,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2457 u16 16),Z6082,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,Z7158,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4588,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1946,Z5558,Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z6496,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3759,Z7353,(R u12 Z474 12)⟩,⟨Z1402,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1402,Z1402⟩,⟨Z2171,Z5701,Z2171,Z2171⟩,⟨Z2796,Z6692,Z2796,Z2796⟩⟩,⟨⟨(R Z694 u16 16),(R Z4041 u72 72),(R Z7607 u104 104),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5116,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2297 45),Z5858,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2998 u124 124),Z6841,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,Z6992,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z4414,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z6207,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3618,Z7221,Z293⟩,⟨(R u93 Z1281 93),Z4651,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2015 103),Z5586,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u84 Z2661 84),(R Z6540 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z512,Z3818,Z7385,Z512⟩,⟨(R u84 Z1441 84),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2199,Z5739,Z2199,Z2199⟩,⟨(R u103 Z2832 103),Z6731,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z756 80),Z4154,Z7703,(R u80 Z756 80)⟩,⟨(R u93 Z1583 93),Z5147,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2320 109),Z5956,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3046 u124 124),(R Z6860 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,Z7018,(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),(R (R Z4503 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,Z5480,Z1848,Z1848⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3654,(R Z7266 u104 104),(R u103 Z341 103)⟩,⟨Z1335,(R (R Z4700 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨Z2743,Z6584,Z2743,Z2743⟩⟩,⟨⟨(R Z559 u76 76),Z3857,Z7515,(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R Z4874 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z5781,Z2224,Z2224⟩,⟨(R u88 Z2870 88),Z6765,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4194,(R Z7743 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5180 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2337 45),Z5993,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3171 64),Z6887,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z7084,(R u65 Z128 65)⟩,⟨Z1166,Z4550,Z1166,Z1166⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5518 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2557 113),(R Z6370 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z3712,Z7313,Z406⟩,⟨Z1358,(R (R Z4728 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5662,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2773,Z6640,Z2773,Z2773⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z3983 u72 72),(R Z7542 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5088,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u12 Z2246 12),(R (R Z5814 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2969 u60 60),Z6804,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u84 Z924 84),Z4318,(R Z7774 u104 104),(R u84 Z924 84)⟩,⟨Z1753,(R (R Z5244 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u45 Z2386 45),Z6022,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3260 u128 128),Z6918,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38572 ok38572)
