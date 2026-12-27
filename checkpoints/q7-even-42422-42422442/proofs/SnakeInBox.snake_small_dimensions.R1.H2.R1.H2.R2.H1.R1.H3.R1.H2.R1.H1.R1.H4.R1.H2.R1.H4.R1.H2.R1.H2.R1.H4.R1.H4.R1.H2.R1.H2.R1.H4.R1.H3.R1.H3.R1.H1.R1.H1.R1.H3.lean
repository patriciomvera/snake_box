import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 135252279214136) (lf 57349)) (node (lf 1302673) (lf 1080987068958376032) (lf 1302673) (lf 1302673)) (node (lf 8523341871) (lf 8855446057362144362542) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 7231799291609604079624) (lf 8389402717) (lf 8389402717))) (node (node (lf 1140924421) (lf 3391803) (lf 127550597431376) (lf 1140924421)) (node (lf 101716168335525) (lf 116557896908816) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 9298167929425630068808) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 666609717912698892) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879765196806) (lf 3285391) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7717953587) (lf 7527046288075924013086) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 1130537656016338952) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 78072573984782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 138549740404776) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 2056272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980628) (lf 7305793441184017317910) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597579) (lf 3358995) (lf 14496399448) (lf 1597579)) (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 8855355988668131672116) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 747672312182259720) (lf 14832738461) (lf 14832738461))) (node (node (lf 900812294115631238) (lf 3342663) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3154485291) (lf 6641584557038233780252) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 9371909871923351961676) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 8560027917512914272268) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1130485979774369812) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 101165002326036) (lf 16040943791) (lf 16040943791))) (node (node (lf 5972877333) (lf 819750800632234030) (lf 5972877333) (lf 5972877333)) (node (lf 101717040857256) (lf 7527172396562072010796) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076770979996205891734) (lf 1130537659237564472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 6789149506826970382372) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 1044936275868319800) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7379409277394614468624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 9298239976024551850036) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 7305793433487435923464) (lf 2089183) (lf 2089183))) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856010252) (lf 8264952078723155656732) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663115) (lf 138552693194836) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 882782498147827724) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 900799095143686160) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 138549069316126) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 10067337238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 9002893894868871446548) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 221195) (lf 13087719478) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 9298167914032467279916) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 1130531063107223622) (lf 123709622493385) (lf 123709622493385)) (node (lf 8389566573) (lf 8560118002699601379364) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 9002983993249698086980) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 7822230214356251344912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430052551) (lf 9371909859828724056118) (lf 14430052551) (lf 14430052551)) (node (lf 1990885) (lf 1071931485487497224) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594819598) (lf 116558702215196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713499443340) (lf 138554572243056) (lf 112713499443340) (lf 112713499443340)) (node (lf 132506789159081) (lf 9076473702282449567758) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516339626131) (lf 900805692213452828) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 9298059825442386935848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 11141341222) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 7231862349700968775702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832345229) (lf 1080976073842098252) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 100067235512366) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 639585921125171208) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 127554489745446) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 1843357) (lf 15033983072) (lf 1843357) (lf 1843357)) (node (lf 1564831) (lf 131953073193006) (lf 1564831) (lf 1564831)) (node (lf 6241820701) (lf 8559964864919107715080) (lf 6241820701) (lf 6241820701))) (node (node (lf 4899282953) (lf 3350935) (lf 1044953868054364248) (lf 4899282953)) (node (lf 128105521160359) (lf 117657408552976) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 9372026963314640552008) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 7231799293808627335180) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 16845471756) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 7231799298206673846292) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 13087604776) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 7895990184446622285868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 16846225512) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298262528114529304756) (lf 882787997585014806) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1089541) (lf 3424537) (lf 15972810860) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 17047249022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 8855392017465150701620) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 9127460872) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3375437) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772000427) (lf 92369446043676) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 131955086458956) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 101164465455116) (lf 7986798663) (lf 7986798663))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025196665124454420) (lf 112160789856286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 9933119508) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 118757188632596) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825377289) (lf 11677491246) (lf 3825377289) (lf 3825377289)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 107762542051396) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 9076545771971115532324) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 30239724199943) (lf 9371657637358869921808) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840311429) (lf 8855337975369133785142) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510321745) (lf 882780301003620360) (lf 6510321745) (lf 6510321745))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103365704237220) (lf 7896026204447548293148) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535388921869) (lf 9298167937122211463254) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040712) (lf 7969885229540465754124) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 963849490866397200) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 6715398561528040243240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 1130512368188047382) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974510) (lf 9002902902068126203924) (lf 1974510) (lf 1974510))) (node (node (lf 1269899) (lf 963880277192015939) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 9372026947921477763116) (lf 1466523) (lf 1466523)) (node (lf 123159866671304) (lf 127553751547984) (lf 123159866671304) (lf 123159866671304)) (node (lf 139105000128700) (lf 9076680879959936892964) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 972886377069412422) (lf 10134560903)) (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 9371954895824997842998) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 972852293551194120) (lf 1892547) (lf 1892547))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 117658213859356) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 1130484879457419272) (lf 16040681671) (lf 16040681671)) (node (lf 1049465172316979368) (lf 7969732108252646506510) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810733704834072708) (lf 963856087936163868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 112161460944936) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 137999850012710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 8781388851895389683734) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551816850382935736334) (lf 1135019269370642508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2072765) (lf 109962840309806) (lf 2072765) (lf 2072765)) (node (lf 1827019) (lf 6789068426640514777096) (lf 1827019) (lf 1827019)) (node (lf 8523751521) (lf 8560118003799113007142) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 13288439878) (lf 1335429)) (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7896026217641687826484) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 6789140484234552836104) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 9298239956233342550032) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 7896161338824648720460) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 9002686724887965515788) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 95668115193886) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 137998105182220) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 6789140490831622602772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145159) (lf 918841537910636588) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 7822230229749414133804) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 16375832692) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 9076689879462610255894) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 7305793459875714990136) (lf 1409392645)) (node (lf 125906229469349) (lf 6420169578360718196752) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 8265105214304626065460) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 130851011411976) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3178833) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 9372081008709192351820) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250834952) (lf 3506559) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025331) (lf 8855401012569777553438) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 1130512368053829652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211053) (lf 7969822183543728963604) (lf 7584211053) (lf 7584211053))) (node (node (lf 1261038683465875464) (lf 1144009971319988270) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 417835) (lf 9371864818334892130348) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 1130531062973005892) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 11006509092) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 9076689904751377694788) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 7822194185559232315408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 112162400469046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305049) (lf 7969885227341442498568) (lf 15101305049) (lf 15101305049))) (node (node (lf 95118293049483) (lf 3490135) (lf 95118293049483) (lf 95118293049483)) (node (lf 103365704188044) (lf 109961632350236) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928820162573) (lf 139652339056726) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960348811304) (lf 8560262104693537964044) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1220629) (lf 13087408144) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8264952085320225423400) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1130537656955863062) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 1098959680724140052) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 8264952088618760306734) (lf 2056347) (lf 2056347)) (node (lf 1007709) (lf 1130534362850115672) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 9076770951952484466724) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1107994367903793222) (lf 11208351879)) (node (lf 31338833174537) (lf 109960827043856) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 9372080996614564446262) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1098953083654602760) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 9371954881531346681884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 1130512367248523272) (lf 14966907023) (lf 14966907023)) (node (lf 16040943819) (lf 91268994875406) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 13087506460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 9371909852132142661672) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 12348489755) (lf 1761367) (lf 1761367)) (node (lf 13724936101521842143284) (lf 101165136543766) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10671546511) (lf 1135023662652096579) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 8855355985369596788782) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1044926380263669798) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 15972810832) (lf 1335431)) (node (lf 1466531) (lf 1144046255204073539) (lf 1466531) (lf 1466531)) (node (lf 1564857) (lf 8265042163909842763828) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045))) (node (node (lf 756683911430455428) (lf 3211591) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044928033423917192) (lf 9372080975723843518480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 9298113888429124780108) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 6789140486433576091660) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 7379517371482252951582) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716465226405969936) (lf 9530466318) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203907735727) (lf 9002749779680795328532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870385950048390) (lf 13087637548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1130512370469748792) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 972859990132588566) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1044936275599687736) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 8855139796094808195088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 123157382692916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114603743) (lf 7305739390291907379208) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059428) (lf 8264925057125391384604) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679563) (lf 9371909876321398472788) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 7231952416195958210572) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940489) (lf 774698305241579536) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447573) (lf 123155906297886) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 1130537656821645332) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194665) (lf 882786896194338836) (lf 7584194665) (lf 7584194665))) (node (node (lf 1261056277933621256) (lf 13087703092) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548459) (lf 117659287601196) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565960) (lf 108862053679174) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089211) (lf 130852890460196) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 1098986069003206724) (lf 4764803079)) (node (lf 127005875314855) (lf 9371720687753653223440) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664485213765386246) (lf 8265105215404137693238) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 942181) (lf 9076689871766028861448) (lf 942181) (lf 942181))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 9372026976508780085344) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 6051207674188580175886) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3557007381) (lf 711654507528044572) (lf 3557007381) (lf 3557007381)) (node (lf 65424633159703) (lf 7527172394363048755240) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 1130504672546062372) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 1044916484659019796) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312397) (lf 1144024269602144328) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 7527091332868290822190) (lf 4094074909) (lf 4094074909)) (node (lf 1007699) (lf 630578719991365640) (lf 1007699) (lf 1007699)) (node (lf 140204310388927) (lf 101166210285606) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 9003056051943247773766) (lf 13356032135)) (node (lf 57728185999397) (lf 112159850332176) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 116561655005256) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 6051198665889813790732) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 3309929) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 139648446742556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855441318030) (lf 1044920334828765192) (lf 130855441318030) (lf 130855441318030)) (node (lf 59930564993069) (lf 9530114062) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 2080563207) (lf 900806791725080606) (lf 2080563207) (lf 2080563207)) (node (lf 135801968418983) (lf 9371954888128416448552) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 16845930564) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 127553416003606) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 1135024762163740739) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 9371900848231422787630) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 9076464691784659927048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 127555697705016) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 108864805060676) (lf 90117)) (node (lf 15100797073) (lf 15033172003) (lf 15100797073) (lf 15100797073)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 7305586267904576503816) (lf 6510321693) (lf 6510321693))) (node (node (lf 2751537157) (lf 3440955) (lf 1099005860212703312) (lf 2751537157)) (node (lf 92919941079177) (lf 9298113855443775946768) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 9371954905720602493000) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 9002677717688710758412) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405331) (lf 7822194193255813709854) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 738675560435449868) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 1044913186124136462) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517546408279781031942) (lf 1135014319085289502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 139649252048936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 14496784472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 882787995705966614) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1335443) (lf 3277079) (lf 134154915053656) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 17046683683) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 101164197019656) (lf 16980353181) (lf 16980353181))) (node (node (lf 900812294115631236) (lf 3375433) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7181033515) (lf 7822176177757792567324) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 8781388846397831544844) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 3441021) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 109961766567966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102158438002440724053245970) (lf 1130493676355878932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718439) (lf 107762072190996) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825393673) (lf 963865983540813870) (lf 3825393673) (lf 3825393673)) (node (lf 516157) (lf 8855337969871575646252) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1130538758749208632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 7231871364596804927524) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 8781695115361749106744) (lf 13221568645)) (node (lf 1368103) (lf 7526983229984559317008) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 138550545711156) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 882780299124572168) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 98966515908636) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 7969876222341210996748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 918813493921603600) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 139648580960286) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974708232082422267924) (lf 16845553686) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175186152) (lf 891794095449096212) (lf 16175186152) (lf 16175186152))) (node (node (lf 1286299) (lf 1144014371850010678) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 9371954890327439704108) (lf 1564827) (lf 1564827)) (node (lf 123159866687700) (lf 138001997725766) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389566525) (lf 7305793448880598712356) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 1044942872938086468) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 98965710602256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503794375) (lf 8855446061760190873654) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 1098953083654373384) (lf 1876163) (lf 1876163))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943849737030778894) (lf 9298113862040845713436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120960038027404) (lf 139654083887216) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080992019110461640) (lf 6125057700878335901710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670547) (lf 918820090991370268) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 9371846801737359360040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 16845684774) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 13690830915) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548469) (lf 9371765740242601426990) (lf 1548469) (lf 1548469)) (node (lf 2056413) (lf 9076437670186895654920) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 11140956198) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3457291) (lf 13288210502) (lf 1106053)) (node (lf 1843345) (lf 1135030259721961507) (lf 1843345) (lf 1843345)) (node (lf 2089151) (lf 138550143057966) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 9076473698983914684424) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 9003056061838852423768) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 123154966773776) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 138551887888456) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 7305586270103599759372) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 3309941) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 882790748511567884) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 675621313334919188) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 8264925065921484406828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 1269868) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041811574325428) (lf 9076680872263355498518) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 872488965) (lf 3375389) (lf 16375513196) (lf 872488965)) (node (lf 99517413531813) (lf 1144052852273938499) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 8523620447) (lf 118756383326216) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9372026965513663807564) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 3359103) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593222676) (lf 8855392005370522796062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 16845537300) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 127553281785876) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972860937) (lf 13087653934) (lf 5972860937) (lf 5972860937)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 138001863278660) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050110474928310) (lf 101166076067876) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 8560181070686570725444) (lf 11074183301)) (node (lf 56628540203047) (lf 92368640737296) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 109963377180726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510288977) (lf 9002893888271801679880) (lf 6510288977) (lf 6510288977))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119165653132) (lf 8264961085922410414108) (lf 95119165653132) (lf 95119165653132)) (node (lf 42336231399437) (lf 9371954913417183887446) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 972854491232206860) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161207443) (lf 1080943082922860560) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8264925063722461151272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 137998776270870) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175186152) (lf 972858889278717972) (lf 16175186152) (lf 16175186152))) (node (node (lf 1286173) (lf 1080973869248479299) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 138550008840236) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 138004279394384) (lf 778333) (lf 778333)) (node (lf 1139548161054572732) (lf 7969885242734605287460) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 1044943972181082182) (lf 11208302727)) (node (lf 31338833174565) (lf 7896107262643771342864) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 131953610063926) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 1044909887589253128) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582794) (lf 3539297) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 8855446047466539712540) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 10402988040) (lf 13624729743) (lf 13624729743)) (node (lf 1080992019110232232) (lf 8560027918612425900046) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954848892909928580) (lf 1080949679992627228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 8855392010868080934952) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 1130522264866586662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781798452) (lf 91269531746326) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10551960965571011592206) (lf 1144026463994478659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 9298059828740921819182) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 7231790284410349322248) (lf 2056415) (lf 2056415)) (node (lf 8389533793) (lf 828753598149492774) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 14496235600) (lf 1597573)) (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8264961099116549947444) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 8560027915313891016712) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499205) (lf 3293509) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160329) (lf 9372026932528314974224) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 8265096220299510841420) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 9076473701182937939980) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 3277175) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 972854493581082636) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 7231862348601457147924) (lf 16175194343) (lf 16175194343))) (node (node (lf 819742003734659206) (lf 1080971124496269356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 8264952087519248678956) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 16846323828) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 1044917583902015510) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 882806687403638840) (lf 2483134469)) (node (lf 125905424130181) (lf 6641530507245635469328) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115943860034904130) (lf 8855401024664405458996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523603999) (lf 134149546344456) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624270987) (lf 3211601) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 8855211860285916020764) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 8265105231896812109908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 9396125708) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 702640711203520528) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 117658348077086) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130522263658627092) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 8560117993903508357140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056275651919880) (lf 1008913530995081268) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 94905178124558540946620442) (lf 8855392013067104190508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288981) (lf 138001863508036) (lf 6510288981) (lf 6510288981)) (node (lf 1007731) (lf 118758262374436) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 972885277557784644) (lf 1006706695)) (node (lf 100617059377319) (lf 8855211853688846254096) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 8560181037701221892104) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479093899) (lf 3539287) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9372081014206750490710) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960214593576) (lf 972854492574449676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1946329107) (lf 1134986279256612880) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508519) (lf 98967321215016) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319253) (lf 1130538756467507222) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 972858890620960788) (lf 7852679251) (lf 7852679251))) (node (node (lf 10478164998020038606868) (lf 1135017065582231619) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 8855247898978539700270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 138004279427176) (lf 778323) (lf 778323)) (node (lf 8523800687) (lf 1044925280752042020) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 8560262136579375169606) (lf 13355835527)) (node (lf 57728185999399) (lf 7822338300747308433424) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 7822338331533634011208) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 6051171644292049518604) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226315) (lf 3211625) (lf 25839664226315) (lf 25839664226315)) (node (lf 1071961176664260774) (lf 131951865233436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 85221278613512) (lf 16040648847) (lf 16040648847)) (node (lf 16040943787) (lf 101164599672846) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519248516) (lf 1134992876326379548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669479) (lf 8855446054063609479208) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 12349300792) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 107762206408726) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12819095703) (lf 1144030862041055299) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 112161863598126) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 8559955857719852957704) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 107764488110136) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 16375513168) (lf 1597575)) (node (lf 1351717) (lf 1144046259834699888) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 109963242962996) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 7305658325498614562824) (lf 16980353237) (lf 16980353237))) (node (node (lf 900799099506311300) (lf 3227975) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1044936279962468488) (lf 8264852999531353325596) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 8265105227498765598796) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 7231862344203410636812) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745353871) (lf 3219847) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 7527091324072197799966) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078722576) (lf 16845488142) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 9076536755975767752724) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851398) (lf 1135014320024813612) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 9371756731943835041836) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571270) (lf 138001057972280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 9076770944255903072278) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 101162318168120) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 85771570872336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 9298167918430513791028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 828737103596027912) (lf 1827031) (lf 1827031))) (node (node (lf 42332338626571) (lf 3277139) (lf 42332338626571) (lf 42332338626571)) (node (lf 11068532857727317475340) (lf 95667980976156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772262603) (lf 123159530176596) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 828739302619283468) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724123619464) (lf 878296495001272336) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 7969876226739257507860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 237595) (lf 1144013272338382900) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 9371909854331165917228) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 138001997496390) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 134151425392676) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3457321) (lf 1107993268392165444) (lf 1543626759)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 8855401025763917086774) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106994141370981130044981282) (lf 972852292208951304) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142112669538808283150) (lf 9298077833243826683932) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 138553498501216) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 82472901722126) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5704491029) (lf 774708756574732316) (lf 5704491029) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 8265042157312772997160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 1044925283906158628) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 1098959680724369428) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861589) (lf 954875276826345539) (lf 12684861589) (lf 12684861589)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 7969624018563054534664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 107763280150566) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 1044953867785797712) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 9298077826646756917264) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 117661166649416) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 81373255860236) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961376916589078724614) (lf 3342697) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 130856783528078) (lf 1130531058946473992) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930637) (lf 118756785979406) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691241495) (lf 10940039198) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418967) (lf 131952670539816) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 13288824902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 135249997512726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671595665) (lf 1135024766928781398) (lf 10671595665) (lf 10671595665)) (node (lf 4228309023) (lf 8855401021365870575662) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 6124994647185017716744) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 12348915768) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 13153992772) (lf 90119)) (node (lf 1843359) (lf 15033720928) (lf 1843359) (lf 1843359)) (node (lf 1564855) (lf 9298167915131978907694) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 675614716265152520) (lf 6241820749) (lf 6241820749))) (node (node (lf 2751602697) (lf 3473723) (lf 130849266565200) (lf 2751602697)) (node (lf 128104447402149) (lf 9371900831738748370960) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 131954818023496) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 6051207673089068548108) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 7895981169550786134046) (lf 7717969971) (lf 7717969971)) (node (lf 44535388905489) (lf 1130493675819008012) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 82473304375316) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 1144001175226966046) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 9372080988917983051816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 16846094424) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 7969876227838769135638) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1597587) (lf 3375385) (lf 15570141288) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 17046986878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 9298167940976408625308) (lf 107761266884616) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 8264898035527627112476) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9298167931624653324364) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 9076536751577721241612) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 3473789) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 7896125284738862252062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 1130494775867523092) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 108861583835156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972877321) (lf 1080959575597277230) (lf 5972877321) (lf 5972877321)) (node (lf 499763) (lf 109962706092076) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 891820488761327684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365750) (lf 8560036937906308562980) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 1071957873766793272) (lf 10000375941)) (node (lf 30239724216359) (lf 86871082516496) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 139650057355316) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 7969876220142187741192) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217707533) (lf 3473749) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 9297969746852769595420) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 8560172032700990390284) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 8264916056523206393896) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1130504671606538262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175186152) (lf 7969885233938512265236) (lf 16175186152) (lf 16175186152))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 131952938975276) (lf 2056383) (lf 2056383)) (node (lf 119311374647496) (lf 1130538759688732742) (lf 119311374647496) (lf 119311374647496)) (node (lf 114852565098911132447113276) (lf 7969876235535350530084) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 9003056050843736145988) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 7379517363785671557136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512007) (lf 123157516910646) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 1107960283043332104) (lf 1876131) (lf 1876131))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 9371900838335818137628) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 9372081028500401651824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080992019110461608) (lf 90169483231246) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516339626117) (lf 918841536836894748) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 8265060171711282511912) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 1130504672680280102) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415221) (lf 7969732112650693017622) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8117414155484147122316) (lf 13691805772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548461) (lf 7527172397661583638574) (lf 1548461) (lf 1548461)) (node (lf 1810587) (lf 5534689829625983565832) (lf 1810587) (lf 1810587)) (node (lf 8523849841) (lf 134151559610406) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 118760544075846) (lf 1138821)) (node (lf 123155906789520) (lf 1135030264486920288) (lf 123155906789520) (lf 123155906789520)) (node (lf 12819292335) (lf 139649654702126) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3178821) (lf 1071984262045859944) (lf 110510650499207)) (node (lf 101716168319113) (lf 9298167898639304491024) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 139651399532616) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 675616915288408076) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745239183) (lf 3342709) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1130511268005314572) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 7969669061156398088212) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532423) (lf 918828892922937388) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 2056300) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 891795194960723990) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 16509747308) (lf 1409359877)) (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 138552156323916) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 9395896332) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851340) (lf 3383707) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973740197) (lf 116558836432926) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385))) (node (node (lf 5973155861) (lf 1135002771931029550) (lf 5973155861) (lf 5973155861)) (node (lf 516139) (lf 112161729380396) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 1130522266879852612) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 107763145932836) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 891820485607211076) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 6420241635954756255760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 7896125297933001785398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 9076680864566774104072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 103365704237196) (lf 100066027552796) (lf 103365704237196) (lf 103365704237196)) (node (lf 59928820162629) (lf 131955757547606) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 1044912086343876620) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161436819) (lf 10939924496) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 95668786282536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 1044920335768289302) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974504) (lf 1044916484390387732) (lf 1974504) (lf 1974504))) (node (node (lf 33537050976269) (lf 1080973874818842696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1400987) (lf 139649520484396) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 16845209680) (lf 761939) (lf 761939)) (node (lf 139104999932092) (lf 8560181053094384680996) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 108858899562566) (lf 13355786375)) (node (lf 22542605918217) (lf 8265042144118633463824) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 9003056017858387312648) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 123155772080156) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 16845438984) (lf 16040681615) (lf 16040681615)) (node (lf 1080992018976014504) (lf 738668411462385678) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 954862087519248530) (lf 10940022812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091735) (lf 116559507521576) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 137999850242086) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 7231871356900223533078) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10551960982613777399830) (lf 14227767363) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 9371846805035894243374) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 7305577260705321746440) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 1044926379995037734) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 15570108496) (lf 1138823)) (node (lf 1368227) (lf 1135039055815114819) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 100067638165556) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 738665112927502344) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261111941) (lf 3342661) (lf 110512261111941) (lf 110512261111941)) (node (lf 828755251310133384) (lf 138548129792016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 8855392030659290234956) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 6125057699778824273932) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3342711) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 137998105411596) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 8560027921910960783380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963857191810515078) (lf 11544059948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655849) (lf 8855247897879028072492) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 16846340214) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 82470620495894) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 882806689282687032) (lf 4630618117)) (node (lf 99517413499013) (lf 7822122127965194256400) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 117659824472116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 135249057988616) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624500363) (lf 3244369) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 94568469331996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 8855401042256591503444) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 134149814779916) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956877) (lf 878287698908119056) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573477) (lf 9371909846634584522782) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1044920335634071572) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913489) (lf 828743702544842772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056277933637652) (lf 12080930868) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564861) (lf 116559775957036) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 1130537660042870852) (lf 5973385289) (lf 5973385289)) (node (lf 1007723) (lf 127554355527716) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1044942872669454404) (lf 1543577607)) (node (lf 96218610196615) (lf 94567664025616) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 891787500258377736) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3211609) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841409253391) (lf 7896125283639350624284) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 6051198666989325418510) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704425491) (lf 1135014318145765392) (lf 5704425491) (lf 5704425491)) (node (lf 65424767508503) (lf 8264961092519480180776) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237829) (lf 11007123492) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577896691) (lf 9002983966861419020308) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606860) (lf 1135017070347386952) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 76974940848136) (lf 778315) (lf 778315)) (node (lf 8523800639) (lf 9003056033251550101540) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9002983994349209714758) (lf 11208417415)) (node (lf 57727112241161) (lf 8265060158517142978576) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 8855355999663247949896) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 78074720927756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25839664226311) (lf 3228009) (lf 25839664226311) (lf 25839664226311)) (node (lf 1071952929991475342) (lf 9298239962830412316700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528134) (lf 137997836746760) (lf 130856783528134) (lf 130856783528134)) (node (lf 1126030764498567338) (lf 107761669537806) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 123156577386536) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 16845832248) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 10066984982) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14966579351) (lf 1080981565829988419) (lf 14966579351) (lf 14966579351)) (node (lf 16980091037) (lf 9298077843139431333934) (lf 16980091037) (lf 16980091037)) (node (lf 2056395) (lf 666607518889443336) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 12348686392) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 16509747280) (lf 1204363)) (node (lf 29140078370853) (lf 16912769148) (lf 29140078370853) (lf 29140078370853)) (node (lf 12752224440) (lf 7822338320538517733428) (lf 12752224440) (lf 12752224440)) (node (lf 14832803997) (lf 747672310303211528) (lf 14832803997) (lf 14832803997))) (node (node (lf 7379454313395251101828) (lf 3260743) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 8855148809891132719132) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 8855401037858544992332) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 7305649320498383061004) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 8264961087021922041886) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901350691461164236816) (lf 137998239399950) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718443) (lf 6789149498030877360148) (lf 17114718443) (lf 17114718443))) (node (node (lf 1543675913) (lf 1144008871808360492) (lf 1543675913) (lf 1543675913)) (node (lf 12416639145) (lf 8264961094718503436332) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 1130522266074546232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 1044917584170647574) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1071957873766563896) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 9371648630159615164432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9371954894725486215220) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 7969822176946659196936) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143932939) (lf 3342675) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532865973856059404) (lf 9371729701549977747484) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13758980235) (lf 9371954912317672259668) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 828739304498331660) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 810727102260609040) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 9371954882630858309662) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1130494776001740822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194641) (lf 8560172037099036901396) (lf 7584194641) (lf 7584194641))) (node (node (lf 253979) (lf 12215148598) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 8855446056262632734764) (lf 2056381) (lf 2056381)) (node (lf 119311441764553) (lf 1130522267014070342) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 135250937036836) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 8560262135479863541828) (lf 2617368583)) (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 117659958689846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 1044909887320621064) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3539291) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 8265096193911231774748) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960038027460) (lf 139653010145376) (lf 120960038027460) (lf 120960038027460)) (node (lf 132506789388457) (lf 675618014800035854) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5704687637) (lf 878296495806578716) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855654) (lf 8855337967672552390696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 1130531060825522212) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 6125057705276382412822) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345237) (lf 963882476215304259) (lf 14832345237) (lf 14832345237)) (node (lf 4094009373) (lf 8264961095818015064110) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 630578721870413832) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 11140726822) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1122313) (lf 3506487) (lf 118754504278096) (lf 1122313)) (node (lf 57728185999369) (lf 9371864802941729341456) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 9371909869724328706120) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 666609716033650700) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 92369580261406) (lf 3691421747) (lf 3691421747)) (node (lf 130856783495310) (lf 137997836976136) (lf 130856783495310) (lf 130856783495310)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838725143) (lf 10603749406) (lf 5838725143) (lf 5838725143)) (node (lf 105015642742935) (lf 9298239969427482083368) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 16845946950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 828744800177422358) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302685) (lf 1144031961552699459) (lf 1302685) (lf 1302685)) (node (lf 8523341879) (lf 117659421818926) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 82472499068936) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 130854232637496) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3293449) (lf 118760409858116) (lf 548871)) (node (lf 1286289) (lf 15033172035) (lf 1286289) (lf 1286289)) (node (lf 1564847) (lf 9371954891426951331886) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 7969669054559328321544) (lf 8389369941) (lf 8389369941))) (node (node (lf 4899086345) (lf 3506491) (lf 134148204101712) (lf 4899086345)) (node (lf 101716168335497) (lf 8265105194513416765456) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 9298239987019668127816) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 82472767504396) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3195253) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 8855211861385427648542) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 10403020812) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 6789077440436839301140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 11275624488) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 6715398563727063498796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 15570526312) (lf 135804250415315) (lf 135804250415315)) (node (lf 1103514964915290292) (lf 8560172038198548529174) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 17046683715) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8265096207105371308084) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3457353) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8855193845887406506012) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 9371954907919625748556) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 91268860657676) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 8855355976573503766558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 10403086356) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 9932767252) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155863) (lf 11678277678) (lf 5973155863) (lf 5973155863)) (node (lf 499755) (lf 7822338316140471222316) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 1130512371275055172) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 747687705345048612) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 891820483728162884) (lf 11074117765)) (node (lf 25841275035655) (lf 9297870661063897497616) (lf 25841275035655) (lf 25841275035655)) (node (lf 117111747289221) (lf 9372080995515052818484) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 9371756723147742019612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162635) (lf 123159664394326) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 891789697402585100) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161191059) (lf 954842291477438480) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 94569274638376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1130511268676403222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175186152) (lf 8560181044298291658772) (lf 16175186152) (lf 16175186152))) (node (node (lf 1269907) (lf 954873077803057219) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 9298239971626505338924) (lf 1466539) (lf 1466539)) (node (lf 123159866687688) (lf 138003205521488) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105000128732) (lf 8560172045895129923620) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 1098986069003436100) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 8560262102494514708488) (lf 1990887) (lf 1990887))) (node (node (lf 7526974222789667537028) (lf 3473761) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 8855401011470265925660) (lf 131403384971431) (lf 131403384971431)) (node (lf 120960037978252) (lf 139654889193596) (lf 120960037978252) (lf 120960037978252)) (node (lf 8855486620552901755048) (lf 7231862345302922264590) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117108525670533) (lf 954848888547205148) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 8855355982071061905448) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1130512369261789222) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300533) (lf 8560027923010472411158) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 1548445) (lf 8855337970971087274030) (lf 1548445) (lf 1548445)) (node (lf 1827027) (lf 81372987424776) (lf 1827027) (lf 1827027)) (node (lf 8523849825) (lf 135251071254566) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 127556637229126) (lf 1204357)) (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9372080992216517935150) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3195205) (lf 1099005860212736104) (lf 110512261111943)) (node (lf 128105521160357) (lf 131951059927056) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 9372081006510169096264) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 7969669056758351577100) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3162487) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 8855220868584682405918) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 85221547048972) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 90169885884436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 918828887084392492) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 16846274670) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260759) (lf 8560181045397803286550) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 135255903092846) (lf 4630585349)) (node (lf 125905692598437) (lf 5829873768000938803216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9127690248) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 7895981168451274506268) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258756) (lf 139651667968076) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 118756651761676) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851336) (lf 3408255) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973740181) (lf 8265105202209998159902) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 1130511268542185492) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 828743700665794580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155849) (lf 1135014320159031342) (lf 5973155849) (lf 5973155849)) (node (lf 1007679) (lf 9298077842039919706156) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 1044942876092203076) (lf 6510288983) (lf 6510288983)) (node (lf 1024123) (lf 108862657576996) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 9002902928456405270596) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 7527046280379342618640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 891787498379329544) (lf 15101321433) (lf 15101321433))) (node (node (lf 112709673787531) (lf 3473751) (lf 112709673787531) (lf 112709673787531)) (node (lf 846771849111306380) (lf 8855337961075482624028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 76973062357004) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 9664225296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1098963531296833558) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 81371108868116) (lf 1990771) (lf 1990771))) (node (node (lf 10478020865789331144716) (lf 13422362691) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 9372080991117006307372) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1130531064315183192) (lf 761931) (lf 761931)) (node (lf 1139548161054572732) (lf 8560262117887677497380) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1098987168514834502) (lf 10134610055)) (node (lf 57727112241189) (lf 8855337954478412857360) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 139650191573046) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1071931485487726600) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582788) (lf 3342691) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845511) (lf 1130511267736879112) (lf 16040845511) (lf 16040845511)) (node (lf 7449976939) (lf 8781388847497343172622) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 10469531676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505339063) (lf 117659019165736) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 1130537658029604902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 7305658333195195957270) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399822) (lf 14228676692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 8265060175009817395246) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 666607517010395144) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 91266713518118) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 884816) (lf 1204359)) (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9371765743541136310324) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 91268592222216) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261177481) (lf 3162439) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962468516) (lf 139647641436176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 116561923440716) (lf 57730333745161) (lf 57730333745161)) (node (lf 1099005867796758692) (lf 90169349013516) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 98966650126366) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396644407632368042000) (lf 10403037198) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114734831) (lf 738671709997269012) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386419851410) (lf 11543273516) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825639465) (lf 98967589650476) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1130511270958104632) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 1107967979624726550) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 891813886658396216) (lf 2483200005)) (node (lf 125906229502117) (lf 8264843985735028801552) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 8855446060660679245876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 7231952413996934955016) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3293521) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 6715398554930970476572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296242312) (lf 117661971955796) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577847527) (lf 135249326424076) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956873) (lf 711647910458277904) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 8855446048566051340318) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1098963531162615828) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 7305793440084505690132) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056277933637640) (lf 12080144436) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 1130538759554515012) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 11006738468) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 107759387934788) (lf 2617319431)) (node (lf 100616656707719) (lf 9297933711458680799248) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504451858498) (lf 116560447045686) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 876645) (lf 9002902895471056437256) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3277145) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810447) (lf 8265060165114212745244) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 9298240000213807661152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 81373390077966) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004465171) (lf 1143993478645571600) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 100066832859176) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007239381) (lf 16845668388) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 9076770943156391444500) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 1144024264971190339) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 7231754255613330292744) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 9076870031144286797860) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 1044943972449714246) (lf 13355901063)) (node (lf 31338833158153) (lf 8855355968876922372112) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3260777) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 138548935098396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122059348295822) (lf 1130522262853320712) (lf 122059348295822) (lf 122059348295822)) (node (lf 68726792478765) (lf 108861181181966) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080563219) (lf 1144000075715338268) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 9298167911833444024360) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 13154607172) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 118757322850326) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 105014031999119) (lf 14362001475) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 9002677715489687502856) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 118759604551736) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3522833) (lf 127557845188696) (lf 1335435)) (node (lf 29140078338053) (lf 16912449603) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 8265060178308352278580) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 8560036922513145774088) (lf 16980353229) (lf 16980353229))) (node (node (lf 900812293645844612) (lf 3293511) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 117661435084876) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 7969732107153134878732) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 8855256897381701435422) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 675621316220600340) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 9002758786880050085908) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393685) (lf 810743601377476654) (lf 3825393685) (lf 3825393685)) (node (lf 12416622761) (lf 100067101294636) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 1130531062167699512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 91270471270436) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1098979471933440056) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 6420178585559972954128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 131953475846196) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 8560117987306438590472) (lf 14967038111) (lf 14967038111))) (node (node (lf 42332338626565) (lf 3375445) (lf 42332338626565) (lf 42332338626565)) (node (lf 90673421238057828838834188) (lf 7527082315773431414812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1925323) (lf 131955623329876) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 819734301515366416) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 131951999451166) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 10403102742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 882786898073387028) (lf 7584161873) (lf 7584161873))) (node (node (lf 221203) (lf 12214362166) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 123156845821996) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 1044943975603830854) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 7231952429390097743908) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 972885278900027460) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 9371729694952907980816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 9298122883533751631926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925349) (lf 74774039101448) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328850567594852366) (lf 8855392004271011168284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 9372081019704308629600) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108474212521) (lf 8781325797102559870990) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801187861) (lf 783712101566103580) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 1130537657895387172) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 90170020102166) (lf 16309182643) (lf 16309182643))) (node (node (lf 12684861581) (lf 1008918473160097827) (lf 12684861581) (lf 12684861581)) (node (lf 8389107757) (lf 8855256906177794457646) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 78074452492296) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 118758396592166) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1140924423) (lf 3359035) (lf 1098997064119550032) (lf 1140924423)) (node (lf 10920940896786378424328) (lf 8855391997673941401616) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745223) (lf 123158724870216) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 7969660049559096819724) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879765196810) (lf 3244399) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3557187603) (lf 6641602572536254922782) (lf 3557187603) (lf 3557187603)) (node (lf 1071978770662473870) (lf 1098963530357309448) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722466349) (lf 9530343438) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838921751) (lf 13087522846) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322663) (lf 9372026945722454507560) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1269840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 7969822184643240591382) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15100797085) (lf 1080987066810892384) (lf 15100797085) (lf 15100797085)) (node (lf 4228243487) (lf 9371909855430677545006) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 6789077433839769534472) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p34294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65a903c63b0bf1481632785c6a4071a9422d520183b201140735151a2a221628ffc05923bd0de61bc837f07a5245644489149127085413247f78fee224a487c919121d47f6359849d23f71a3437451f9809a462a8fbc567067e1e1a8fac89922e945de3559176a3e70dcc13251f1883e00bc21c51e5884e47922cbc5970bf147be40e8838a3db00bc8e451eb84221aac1ac824ea3cb01348f251e984221ab412751218d6a44828f3c92111c619328f2c4a708a1478e44f91d5049947860ec80450fc1477e21086a90ae611728eec00b00361a442ad8450a3b7076400580170aba05aa8ecd0d71131475e3d387a90d6e44ca8eac8df10ad474e44b888ca3a319b4395458d8b1a16242fc51cf8d9e473622d91cba28e23c28e4c41f0d0a14d421c51519112228422d4459884211622d1c429093e45422d0c5a10bce168a8e3c7550d2219d28e2c5370871470e2e484610b85454e348855b22a5429621390a4a38301140ec917ea37f0d648d351bd8d5215e422e51bb83ea463a403c8df100d46e6034809e87171af4036846c87130e241df838aa36f1a2c37451b58f020c2c3c251a78422469a8d9c04100da027a8d8c199032e003c085809aa35f214c40ac911102946b62c8846ca357003c0058192a353002c0ca51a78d42018412748239202208a8d2c63b08c2166a86ac07921a9438e20a90e28337178c2ee84110fbd065e0cd8017032d468e10980470471468625c84f6a33f050c0b4478b8ed22b823c2c78b0cc21e12492c92510c32414430519d89fa13d4059811ca3371a7c367519985420b7a8cbc6950481465605580e4a3271d543c1436f86de0da41e95191881a0e0a8c7c143032940f632e90398cbe1caa397d039207a1cbc81d518d818a2b5a47dc88911f5225e48c889708b508961078033056a08928c5c14302dd1eae055811c8f4f1e9c33387aaa313405c80c872f2029461e10a82678d7e099a874c40721d1461621386110c26114a43cc91710f1460e16482d1054e039a8c0c3750b3945fe05580e6a2fb07240e180e6a2f7149c3b049079236241a8bcc217054e009a8afc05922bd45de1a9824ea2eb1ab422dc42108b545ce210806508b945c64248909920224228b7c30707a545b6026816aa2d7085435d8674a2d318dc27b5167850e1aec0358262a2cb15248a95163909e23c245bc8df116d45868a388b0a2bf108422d915d8116225c48c8802a2b7125423d8cf0a2b30a9417851579b420c6c69c49239246230e48b88c2a2ab047427b5153884e12a48a8c04308a1453e33a87bb0eb617e28a6c4a70dc5452e35786e4886f107c21b44578842115a8a4c843228f246444b51458bca17dc26f5143841e08928a0c06901351d5e3dd8756a27f107c33e8487086d44f615283d28eaf1d5c2fc513b8cfa122c36747cb854a02c408e477d8efa1f2a3f0c14302d503be32284170fc103ae075800d01dd44e6284812ca26f186421e84dea26b1ee431e879f0fbd1de60de83fb02f607b23b9c7790ee619d23e6c7b907d218543e651338c7244c63dc840b0fc115fe2bf912f8ffa20ea896ccd522571f9466e4173967a1f9459b416d8c3e1f32051c16d001e05ca050c0a300160282894c06901411fc6026844c8fdf00243f887eea24f2394414c9171051449620a87e2a2471a342255121842a0dc41448264a23f10443ee454f8a9e15842fc510181620b9408e4007800e0004880511d8c32138a88dc3070709445e0f8911702394466026816ea22f00740ca511589421d2a889d09315b2031455a5111828606623f1c7b90fc5443e2138213009e009a886c5250bf1242e30c85f88fef1fdc485510b8d2a013c227510991be224a883c1f10326007408e484592362112882c7550f51440e0a283d2909b050c025834502dd1fee3fd884c816f072405b51018cfa1b3c86584389567030c0628ab291af240446b502f8d361a7481750ff8972137a5e3c7e90fce2f1a875c22d004d20de8758836a1fb1ee43f050fb8f72099c35d86bf0fc543e635f8264a1ef085413350f587c61072879c149032543c60a18192a1df12e427d50ed82360bda875c92d11c1058e0b38163004d43a615282f6a1cf18642b550e5871e1072871c7b90c821ca43f050e1842a1b0413350df87ca1072407c911101d43763aa8780a1b718541f790d98f6e1f3286bc91b111d43563608264a1a72384464c92d1191234640e88e290bf248442f48cd91d223423fec7fd1199434644988df1095433e1f290ba91ab223c48d88d4a19b21c448b882e8fbb1ee43ee50cb911e246c47950c990e2245c49150c7854a0bca862c6b10dc5430e152822f0591430632e87a48ddb154c2fc46eb8dd6197437650bfa136249a58cc6b70f49240e2018b188fff1ffc48150bd842e08641e950bb854a0b3285cc7b707e61f3a85bc0f1105b1ffc40d812c903b248441648019002207285ac22b07d60b1a437c92110dd42ce215842d0bf142c617e8326a15f14842bf50ad8dfa0af2855c30721530a941f583d2a14f06ec30781d2a14b1a4422850a39086213e48c884e90d324144344865925a2192850c143004d427e292856c923f248448f509d925a20da41fc8e9107d24ae496892aa13720044195099837603040ea9097825a425641689211031424e8498bad01862952849c0c1018e29e2848c4bf09e9) (ReplayFast.packedGroup 6 0x451c3aa91e908b61aa47d441f3a1324714496923b0286463c8dd81c503e607ec27b87e1233e10ac2fa84c1004e199485e8451068615a2776c0691f6209a487d809b023e445c90f8faf1f6a1cfc34f86d111e223d48a388b508b6146402f8e7309a23bb2935c0310fdd49a61c082670e521e9a78ac1ad1e2948ee7d991e3835a3c3a88bc38f00d242b414b50fb80d243ec04d9117238f463c10185c6a22f01a488b9099238a13e43578fb121f63ebc23885c70c9e468444586dd089e3eb28e2c5e70bde13da88bcfb1222e46f623d8fb4a22f01a41c78297215a3eba87dc38f00d23ec487d9099125a445c346844f0972026c09c84e2a1f70a5c85690faa35f029c16c80fd235e093287dd0fb1f9611ec7e751b19f6a09cc7cf514d8d76098a88bd1171f9611c47e25117890a11e47e1492d8bba24b2445c6e30b8a171c445868b0c2215ba883c637234143ee24884791f9942b6360846ca1331acc236492d8bc213da490d0b324d511462138450923701bc8d8491987ba426248bc0452509244e35b926892231a948f1490580de441a480c06f222d23be10a90fa91db0f7c85648df80ea49fa46ec47f2335236e21391c691b301948de48bd80ca48ea3bec7b70ef9222e346914c83a706ec0e941e9837a07a20f7c1bd03dd1f163d787c48453083c1144223841e088a113c20f044d07560dd81d483af06ec0eb41cf8376073a0e8c1bb03a110ce20f8432886b107c21a443b883e10ea0f6c1bd03d907ae0de81ea84a30844128445d88421172126c21104991f5e3d887d688bf108422f488989164712420c88b108120d64458834903f222c40f47f991121fe2404c88910111fd646f87f4913f237c44f40a9920a02a2456c9051159229e48288a690b7241442d481b920a206a438c91710e1220e49088828fe724843f948ab924222aa442c92d11090506496814090eb24b443a48819202220245dc901122522d648888b4901b246c40647ed92321fb232dc8ef0cb5221e476865a8bb723742ed488591b2176a441c8db0bb5148e45e8522910322ec29143b3910e0eca410c8830765202e44283b28fe722041d9414190420502054c80b015100263f980088fdb1fb400447f58fea00223fcc7f9001147fe0349220a3d301948f45197890247fa8bdc213232d459e10a91668d071eec8bd42258d0608928bac06522e905b63db816c8fe3109c3f85123884e448a880c0712201053e0e3814e8ec31eec3b042b1842e0ac23edc7b90fb51f7e3dc87de84c708541314261842a09820f2c1c303c909061098240847f084c11f423b842608ea11ec2130479097e10a825e889b109c2264453884e114a37ac7bd0de91f263db87c88f8f1edc3e3446d885211b2189c219062514c621685308473084c11c41f9838a07e23e7c7b70f9d113e213844e8897109c22550f980ea43e292ac64124a9494635e9250a24301d48905135882244d2077c7b901dd438603c90e0a217109c88550b98c3e42e2949c05f00ca3b8a948c3c707820e12947c0270cd2098a2b2c1dd0aca1f8293ac811111949ce245927485a30a1c86a424f8d420844939824e85970b2c1dc82d0a51b178427d528b8086127c04f5289814e03f2943c71b0e95471601c91c4a50b07640b4801d01c946fe34e9273237d0e2e25184290b1e0e2a941c043095d42ae0f9819291d31034855483390660ecc474888684cb0a1c035821522ce1aec17382ed04c949fe0a1927ea50301ac14391f290b3222442c520384e6480a93fc381033149f625e84e284cb099493dc36507a549e625c84e2a4ef010c25491b8a2a31a7c8a85275807244ec86591c4a4e7458c36750f9842a0e0487c51cba3961b32938c5ef0b49077e0ef80eca4df08541b986bf04c149b625c84f4a3e708548f948c1924223028e2c41f0cfa4712935c7570bf2052c2985269a3a21e8a933c21105b2093221cc41f0871486e108824ea4070844350921aa3c7084490182d923c5099e03a82150702099a932c69f08b5195e32b86cca4c707640b450d5842a4352930c113004d497e3088652a1ab0dc486a51e7a3ce230292ec69f239947de3aa869123ed466e33d919aa3e71afc8f9525b8fa6338a92cc7c119c123ee40488fb0d99495e47d8808a4ab1ca489251ad80ee46b22a6c54d0bf1494e27885f8a4a310a403b859908d9493e30c856c88a30134228844f0ac613f247ec91b11f913f625c85f889f313e42f484fca49b1a1429d876ea49703f4408c919102123fe48888fea49312e42c692050bf1491e01f809ea3cb1a348f2490d90b21dbc444890ca48b07c40ca5243826e026a8f2c55d23c921fe496887f076549063e08baea47f18dc329523d8caa116a91dc35123d148e601f809aa46f085486a49158f26245442c52358abe1722919c03f013148ae053922aa46319643c9521780ca485a917c42708a148ae91591dea45b116c915c0fd2453205444d52278d621b92912c5ef0bd2166a8fac3c705e1223e447891b00ca47d2911c269244300f409c8098a43f00f490ec1390135486e1a8824ea43317bc2cd433986ea065a197c339065e0f4a90bd1df23aa45de1089176a42b076407352138eba1e92908c68d0961483e34686e4a35b1acc21491aca41b19442ac85c8a35b12848d651bd88420d648de91e923ab475444f520b89b613642fc520983e2)) (q (ReplayFast.packedGroup 6 0x3b8e30a87c69db324b491f4ed58cf21cec364488980c2480a127c889049d222e442882a849f114473c408f812211bc134808f049e12b425282931f3e3ebc7d98fab23a6222c7af834f0332050c8f1424f9f6a02447d8824f1da929062548fc2849f09a42378a4104d211bc251849f1dca3e7c02d86a11f663eb433e913b237e093c47b8fbd069e235c35e91051f7614d4325817f0b713b560488fb1052e09a42378ed514833e7c5208fae9dab023c04a826908de128c24f91cb1db23b8c7748ee70d4219f49398ed5028644441a7839b049e05bc2998006a39709a47cf8fb31f5a1a8402e867d24e6093c1a78f5f22223c3a8d7c73f1f61445e0ec80b6a1f7116c39a91ca94cb184c26e40f98e7e192c532851a81233b9407c806b01220a2c35a82630dd63e8e38d87489ecf03f493a84349ec73d8c7b08e8500be029c2678eeda22e03f2048c0f900d642b477680911f623d7c02d8f67013e010c01e8faf1ed33ed47d68fa31d2d3d9e7d880911dda03e47af805b00d642b413482871f5e3eac0d38fb51f661a7c90f845b1d2e22648a390d711e211447d691531f7629ae33d86ce88a300d42284a65916a23d436846e7880a195e20e83b7070503e67728f9f14ca017c7d8842101223bb432b8a6b0142047c74a82110d5a45d444c889b114222d442c8f5f027239cc0bd817709f2094435780f91d2e1fbc01a8fad0d1a492437384c30e5a14627aec6850871299653286569d3b192c28b4a6b84d20a4c5328f5f1f3e474c7d54a659d2a3eba32bc6571dc923662ae922e8caf3bb40488fb10cae236405081391ebe028408f8faf1f3e108402d8211240a45d473988991142451c0bd817702fa2164478825101f23ed474b87ef237600a40188fad1e1e3a747dd867b12231cfc36448d98cae3bb40488fb11ebe016c1348fb51f5e3e7c34f8911111645d446c8fb9069e451c7de88f10d6e44147dd867b0e7e1b32520d175228e23c43f6c73f0da1195e0488fb100da195c04f8029008600f401f8f5f00b63ed47cf8fad1d2e3c3c108841f014e114409f87ec91ff1cfc7da48539f6615dc7de465780da11b434c923b1dda02447d882690cae214c08f921f235d214e036809b007a458c535817f02fa299452087098c86103c0fc46579ece3d747b4805d05b21cd41268853109e23fc47886570e113bb677690fb0142082c2e35285876a0e32924c043247b1a3422751bd8e3613e287dd1bd05263eac7d890fb237a3bb47d7847101223d7c7d691e5033e3c3a8ded0fb237a3ec2902c6a10d5a3f328e3c307069143ee7d88eed00da426491d846d0cba43ec021844f0972481427d4eed9f623bb48e351d98d621ba2776c06d21323bb28e9c351111502be05780e6a38f3ecc23c8faea36346c47d54c738a7631ca8ddc0350d3e11448ec845c9f4700d4228869f23a51b4e45a88908da31b4c32a86d09d3b159c8524e9580da42625f2c64503f10d0e25e80b683e71fd442b40919f6201a40f9800f0052010c01e834317ca06540f380910142047c74e8ee51027017c7398e9521f21ad413182d30202204c40a90d71136116c32a86a91f923a94750c4cf086d3a5602f8e951f463a8405380fb222f204c40a90d711363bbe91e84369d3b01a41a190991f5d02461a1828b03e602441348069001e06641a7819517ca426401e80431f623ebc4458ee322c63a84534864323412f960348343213207cc0218fb11f5e11c47d6434386863b923f6c7ed11190d0e1a180a1023e01a40f9800f032a079c5f28fb1008600f487d802909f23a7435d826305a63ebc02f8fb502021a7c40a889b08b53a767d7805f1ce63a547d18fa5014e114493a80fa9ce7017c777917497cb3ec40f9800f008600f487d8069215a48ec0ca8199081e190c27d82f909723b947cf8fb91f5a3a5c16c84cf17c90d0e7728e731f6201a40f98043007a09a4007819503ce06641a7834301223a7488b916382463a5a88bc26900d20d3c1a1805f1f6a1a7c22d8eef9136205407d8eeb814e3a5a750ce95099e3e8a74ece9d024629c2739cfb100d207cc021803d04d2003c0ca81e703320d3c1a18091005211b4856923b0d323a847758e731dde3b9c39a84511d47432c93f4ea180d209a41a78343222e048c7508e951d463a6c02e921b0e6a458c93f511780d209a41a78a710687471c8dd8123014e445c1a18fcd090e3f0a88bc46d215a1a6488b805d2436214c40a80faa3773a842438e9a8aab49fc33e803911e6435c21c41f380d2027c2aa81f305263eaa2aac1f300d2026c04f81390aaa46ec92482871f5549261348faf1f3e49244458f0f069e4442924d29308423b947cf8e97042245d444580a7006222841a787f9027a06628ddc269023e11b4856923b0d3246be7728f9f1f723a5c02e91ae8aab3ec42aa91bca2cb050c8dd8027098213ea2aacfb100d211b4776865d1aae355487d9165245e1554924844ea4ff19f4366523b8d7211b28ded1bd1f5d471e77584871dcd445e7d284871f4543ee7da84871f593ea68b0851a9ddb3ecc2488fb4911745d48ea91e888a3133c89f434388f611c47e341f380d2027c03490fb1dda0a2c04d81f3238e047c84c84f90d5e471449682691f623ebc2e392930c8e193c10184f72342065c0ca842b097e0d3c01185c511161cb436e851b089e19d4458856f109e) (q (ReplayFast.packedGroup 6 0x1e4466652b582b2074a864d0c9064d4ace1a683c705914ac61e082c8a55f1c0457a52ad880e0bda2a5c54b0bf14aae17e887ea5530c6415f52a5a54a1352302c3d70c0a031c0af81d6a54f4a840d852a5915a20c2466c8cd12614a8e349823aa5432074413529fa19a0caa94ec04b04714a6e58380c7153944e612982f09edf1a3c11d4e1b818a03dc0f791391bf7206c41e405580aa386c03280631bf5386e02a8e1b00c2380a02ac05500ae01647b752998d1e010411e4e95894a3a52850c06f21410936356824c828b0514189525fa4be0902132c07104c905c61f88170a52f0b7c944c86910153d7629d8f5c81ff01c407f52698d4244ea92fc0e30145494e02484db089d477e34a91dea49719043ef48e98d2a013c474522d80ea0dc4449522b80961a4c1a2823ea453012422648d989362362911c695009e114a90ac6f30561435614090d4a3c7164424d90aca3bf013c91748fb80561a6c093873511f6022a2c5c58b0b0a17e28b2c2d909cd43ee2ae87f0a1a31a6c87d4e73850a39ca7b2c68d1ec93f5e27592529fab076409a91949fa30cec11f4fc7863a3f1a7e4c689086d3f1e34382269f8b11dc22d4ea18d123a827dfc6a50056049c8af4f6989761bd27b3c307070d3d9624e844e9ec71b041314f61886e432c3664f1b8d2608fa78ac5dd0b3d3c4e020809e9ddf0fac85d4eed80d6027a775c68f04793a9629292069d47186493c4e9f912a1fec1134e9d83b2083274dc03d01353a662ba847908b93a1602082ca9cf31a248a190d1087139ce35a868f11d3224c131823f11d208f26aec695047d34161e082cc9a071a5411e48138c7643ba3f6c04101311bb6033809a8ab304cc04c454d86e2438407e923689cf1a8413a824c89c313842f084e684cb0bbc35d90f681ff0bbc8a640fd84a6046c0cb40f99d461142048c52f0eba053a047c5590a99016e772808f00d63ec402d828b2442458c047805b051601ac91086b504c60b4c04884ab094a12b42378fb11ce6017c07c8d5d01fe03f474f80a7099e00d477640fd80d60a2c35a826305a6488407f80fd1d0a340c68281a71d32106c13240fd80be029c01a80fd1ec620542ba889b08b103fe02f87ed0dda48a422c40f99ce6017c7d8808f00b60a2c03592210d6a098c1698091095612b4237912121f203e474f8fd1014e1aa491640f980be3a6c07c918f03ce03fc4098815006a226c8ef8ea481f303e474c81ad1cf103e602f80a7006a03f407c88150a6e226c8ef8f1a9d37017c74d922b1f9139ce02d8091094a3eba6aec09100b6129427c47ed9f8a15d47b040f9814e133c7b3405b9f620244237808f00d6016c07c84a90fda3ed26adc4050839290601a84cf0a3222cc45890d7228e3bba3f6c05f1f5a3da491191ce81f3016c02f8fb108aa023c035809108de12bc02180f9023e3ed434f845b228e23c404c82690fd903e67da805b08aa0244257805f011e01ac237869f08b6226c40a8fb314821aec07c80970272098c1698eeb01f903e60478fb1012211bc021806b01f20262520c45509f1241e39a8fb88acb0c1c1a340e98d7e098a02dc09100b6128c7d7405b9f5e02447d8808f01d20a1c035922122c61b0486a826305a6016c047806b050e024424f8fb1244211bc2b2405b948239cc74f8f65014e114402d924b111915968b185651f692046187868281d33ebc7d98091093e03a408f81391f6a024423785651f611bb67b08e9b00b64a222b2cfad1d2e11442678891116a3a72074c0e90ac90ab615686748acb023c035923323c63eaa127c5e70bde13ea074c091012e0254047806b093e11bc7d980e92529040625c84c1242903e613480f881d309a421482151f6203a48b18fb51f5a355c6aa867d049e13a427792691f7a1a74939913b1e1e23cc0a1810103b247844838fbb02d214cc3a883150edd093e8b28fb91e1e1a6c93940e984d21b042148fb101d213a427780f91aba356c7e08fc71e2a04047ea853515122a042d7925f151504062b286ed124103a610a9165252e3ec478990f70332065c169841305ee00740f381f5054a13ec25c80e91f5a093c446881101ff040400280fe9e2709a41c08f131f7e1a6c34e8fd69f7f49cc7874f139f7e06b478952979e2a3f02949d16108b517b62f685f709ed49ae2b38452a39f1a7c33e91ce9f9f190c0fc4fcd8de63f2e05682b09ce739cc7e684ad1f9539ce25184a51f9d2a1e22884cf23a5244686586c8811f3b947cf8091252612ac256846f12223ec48ba889921ae023c9358fb31f5a3d7c543811f22c606840d3803d24423c3c7d58015002e076490a816902d6130c19f85331f761a142194a8792223ec4048846f011e49ac7af9293095a3ecc2ba84ab1f5a11547398139150d39ce8ba88990422017c2108e731d2e029c01a81770fdd4a567af81a71f554a4e04889111f623ed42379175228e23c43568ed51f6d49ae8ba88990422017c210806923fe458c7398e9703ce029c8c781951e1e04f4935491192223e7a93ac5af199924467d88091011e3ebc23784a500da127c9108fb51f5a3a5c3508fb508a2435c4798910a40b15a40b75203899a44fa8e9c6d30a3129068e984a31481474e7e5849f1f89472e3098652a37f12e426e4fc388220f4a774c6470419244633e89109dcf01a404c4a878b4e24b4325923f150d) (ReplayFast.packedGroup 6 0x340e0278d02a5ab0fa496a53178c464c5a94cc291253149262559248a15b01e4856517b809e45ea999c60d2665059e0b381e4a6cb181c0ad83e103a546461299190a69718349a553638826046c0fc53618e3203ba9afc18f0e1115fe2bf81eca6bb07bc6fd812ea6b713ec2f08652a6b318c40be81ec92070ff448153578b5242ba89cc40d22714d5632284170fbd4d4e38b80eea6a3183c0ea534f8a1604b29a6c17b03d1461e0389186a383470427d534b818607528e0c7ab00e613d25f2c41717c90d8e09a91c086c30d8c1d5836089cf015c27351ed8cfa24448f6526b809a49aa27ece950c76129434685a32492186429284fca69300ec3448438a68f186425c8ea4a68b05f40bf8b20a683071c0e493409b730c841134da9a1ae4cfa580cb011b7211d46d44a3382ba056c519534382b2073a9a0c213008e009a8e6d1cd14d54cfe33e8436a67735846aa826d19d549362bb8c5c9b7f1fdc92640cb9b92032c6df4ba1838e07245d05339879a0eec0e181c901ce03ac02382c8a483071c0e4821500f2009a8aec2c91f7f17dc0e185e5039203ac072804909b93d8e03a837104bd36be31981ee9b4b0ad46aa4d878da610da6c1c67904ea1b326bdc0791ec535de8498a3a9ae71adc1c64d3f88fa3efa68bc4cb1109341e0e181c50419117e356845e885f0144683842f1a2e048c6bf442f80ce10bc6754ba18cc619940134b0188f6121c6d24aad885213d2002c4cf0009248e0ae8922819711c46d7400588e200d428c8a411166001440680ca949b043409d49458d6a1b9244ac05922ba465a422c84511e61b2a423c0c71499203e34e86ce885f049c6bf423b8d6613d2112c4a70dd101464a280511aee013c0218d5519d608ec112826904f609b46c38d610d1a129c35a86e8844b25146c58d0700a235dc11d804f1aaa0ad40218ceb00520894423884b101e201c2178d871afe1344093849501960014045442f809e01342538d071b16355415a8d2707760f3416685f70bca0f242718d7f224613442ad8d91069a0c845c7423b809a349c021889519d501466838d8b128a0eec1e682cd0bee1794217868109a6139402882b51aaa01040258ceb1a4e08ec44ac1ab1b0508ee0258d27008233ac2178029038617942f98895160210dc446884f155a08ec3498d910ade14ec60e815915a52ab60258d27008233ac0e381c504d206740d48d3f1ae646ac0ca8281069e16446b091e91af522560258d27008233ac0e2819d035234fc6b98399235501462f285f7085e13946838d8b09a625141dd83cd059a0144020804b19d6349c44a81a91ae5225644a8d27067a4cec5c748959a4e10bc2f285f31b2215bc99c40518bca17dc21784e51a0e362c2698681128a00a41dd83cd059a35545568ceb00a22e8444a833f0f9e49046c84ba199d6355426986811ae609dc112884b221210dc580c4891afd225626981c516021a040e180a30a6610ec44a87fb044a02241368ba11ac24be469f817d034a2ea42de8d82955b35540e18aad005200fc6938159038608a442591090876056c55651d3a3a610da99dc1c302b22ab299cc53b174d443e35a8262931b1ad43a3494587760f3416685f70bca362c683894509c6355415a898d09a235fa4a2cd071b160eec1e682cd0bee071c0e185e50392084c887933b004e13946bb82690852134c34080351af626444b280c1128a4cfc4e28437012e2254675880926714cfe23a84771b0e0a44675533b838e072499d489788de225a99ec0970dc212ca99dc23d0426198c013498d838e07244c68991004d342e99d84d1099a342a99dcd0f09a636a299cc05901154cde0be81ea8efb186c1f7877c91d31b0403c88e8a66b0cf411d5333818e07528dec461023646f2378c7bd0de217e2998c60325694cbe0c3818d004d4cb631587b10376180c441532b8b42169429285c8a65314942de856aa64f0aac17b5325884e10ac26e53238eea1dec33a5271810a04c2475c6670cba1e1a40fc60326410b0640f88ea85770b041d382ba89ff18ec93884fea6430f7406081d4a63f415472e847720d54c7623884891c714c6e084846b09f1248e30387690f8a248c98a53198b1613da98bc3f50f9d4c5629085ad0a814b9e31192e6a36b46d41a34fa79c2a3f4c13a8fa6898b01cc2d242f98bae131429f42f585f20f0417a5313821a1c6c17b53118e324c32948c25325220bca987c639261b105487e530b8d7e0982984c52d029d4c1e1f490d8a60b177c2cf530380e2097a980d23709f14bfe92890ad07094bf631e9130a5f7130405b51d18cce474212ac25504b60e8297cc37100ea43c20a2c75d0289217643f885d05714bce97982dea5ef190489852f58f621ebc64752f3907e21aa978c24505b54bbe10e82b907620c92976c25305e5075e431909b03ad4bae15082bca5d31c0430587c4a5cf0fd486c41058982041405b52e58fea221a971c3f325a94b7e06b92dea5c30a940868729082a0bda96fc0cd004d4b761158294a5b717a4271425784ae0e0a96cc5ef09c54b5e43c883aa5ab185486c52d38d22113a968c6bb04c14b3e1368fe0a59b096c08382f0a59720d446352c984560d22963c5250b394b163f38c7ea58711a433a52c1848a0d7295fc86910f54af606d82cca577043487452b9867e1e12405c2fd048a202c43482dca56f)))) (q (q (ReplayFast.packedGroup 6 0x3efa586cb0d28a22d2aa20c70f08120f041df83eb023e514c3878409080a0fdca208bdd163a31a407b93ad107a206c5aa83c107d60214a348128a8832dd4a359440a77f4efc33a546b848a300aa34c0b90599514e1158e9c9f7f1e440bf8e0a909714842bf470f9096336ca35945328de070c38786bf0d761ad43ee874522591c3e1cf83991126006c10a82a51f7e1c3ca34546fa8de51c608f820ca8df212ca359453073e0e64a3686bb283551b60e282a5245a4ec40fc85eb271951ae42590c70e36212c66d9469a1c644b2a33c4751c9d508e15294229097514c4258edb873e0e6412f930300ea50a463293a9167205ec76d545f905206da425d453073e0e64425945f16ea3194a31c08528c5519628584d6a8c7300c9d4824528ba019c778545f87320e7c6328b752886300aa2dc68b0e99510e042944328b9212ea29839918ca336ca29945f073e0214a2d82b3062a212aa30d09d2821517e1cf8b7484530214114484b980608a608f824528ba3e7c0509221013211bc753802900863f6c3448229109644240198fdca8bb091470b492992521f12a2dc11f046a0cf404c8b75010a516671987c11c5d515e01e8098a8ab4f247e7545387d610726efcddf1cea049c77c5451810a0e540bd8dfea89f33b46ba827d1b1151366ef8dd5024638a2a25cddf1de609f477e54498d621f8a3e5c7cb0f560b32a23c461288b18ec27a544380d2504aa20c3951fb14fde31d93f6a87f1afc0388262a87b019ca1c8098a8771b948a586b10fb950e6006811ca86f14c42fc54358e0a4bdaa18d351212a04a2600d431180150aea158c62941f1f9450754338cc21b92a18c7e5180d4a9e1f092a7214d0cce19983d2a85f1444097542d90ea20aaa15c7e518d150a612f930300ea3f3aa13c70521f950960348198a847046c17854218f1a1f5a9ddd2d126161f7238ac0691dce003c0cc470fa6ae1c3c38a92b50f764eea74ec3471d3a42d2a0fc01501cd507623786cea837046c87442578316095aa0cd1ab1dcd4f3615290ed882643b2857c0dd058d0d762d690ae85c30b841d882db05ba03c43e993cd03f10b861ad835d02ea1f4c0fc80f105c1505e0bd835ea82b16d465d541380ce3f3aa01c63b08221e7ca015171a5a245c2a08c6330ef1503e03a84fea81b002c12f540b81c6188493c5409a38a16728b8d0e1260613e23b7d1710edd23be322841711dd501e1e3834ca80b1e7c3f154038e2e1f8aa00c70725e54ffe19e82c8a1db1c6c87653fd87de05b29fdc63b21594fe63c687050fad449611582ca8e4b1c948924c9b8a16326a9fbd3b90b394fd623084b0a7af0f4c5f286f327ad4f1e05c81d491df23bc9e39388a7e7105c32292d111de4e229f8caed2696328a9f7cb4b01ee2bea9f6c46109f14fae321871b023643ba9f4c4d320654b6e2ee92daa7cf0efc1a353e58f7a0aa41e953ad8c664eb29f1cbc326ee2bc29f0c6fd05420ae29c3c0e3270d218e54d80f7157120b6416883c9003200443153df97164ddc55c53d9a7b22e729e4c117279149861ff81eea15304649304115838e0c24854410f822a043a779cef326063f629c1c0f707fe4e0a9eec86110614f6e0788be4a7b34ddc56553d782220ac27ffcffb0f823ffa9eac41127a7190438b90fca7a316b465d53cf8f020d2a0b2c865105505860b08165004d4f360ba8360a72318649c853cb887a13822aac53b0aa94f26088802691df099c477807117c94f1e13288ef00ea07e29e2c29f07a54f0e1e383b90691043e08780269b7f0c2c3b04a019b7e3d724ffc9ff140219d29e0c60b0c1e2b5a9dfc4bf0de94ef61848026a7770fac85490bd061619d29c3c62103c91c6638c874a8f3b1e749c353b98bde13d27dfc2f327620bda2fbc5e50bee3efc27153b7809212da156d0bd055a0f4a9dac0471dd54ece03891f2a76301c444953af86160f4a9d6c0f703dd110e221877f0d2d4eae56e934b19254ea660180f716714e9e330865d0f514e961e990bd055219d2556c42b15594e361f5938ca74701d447753a1810a2dd29cfc09909654e7600e8198a7371d6c33a539981e205d47e753978c821f6a9cac06b04bd4e4e1d882dca72310f426e538f81620ac29c6c2c927170cb41e953898c8a105c3f153878f2e19d29bac70126e94e161548f68a70718c40f7538187e24dfe07182cca6fb03dc9a6537b881e0f4a9bcc1810c6207b29bbc60f26414dd606282bca6e71c343898674a6e308ac14e535b8c7613ea9abc3eb046e4cde15282c8a593031493852b58e1e1c5433a4e1b87fe386a92fc04524bd23ee24a88fa948311c452051ed8c6e4d6a6c1c49723d9173e3508d8285f3173c17c489589022252868c47b21a103e624380f8a37711ec8dd51cf88ea473a6dcc62926ad203e33d880e96031a1c6dc40cb9602032a7e2c0591f89248e1ed8922a4d318c499b42258d1a0892922c3d92569459613992689d430fac9644101808a040274cc0631d3139e603792449103015c8b2403380663a820dfc03b1cf105060df81408a47109444041c1884a148a054c1c101514dbe1ee9332a6db18dc877536b8c6e472a9a8c3e126a14da630992789f9300ec7e4424d80ca093299ac69326693d7601c8f5ca6cf01a48c752e987be4ba246cc04d11b1478e03b91e2a6c7190c9b1526b8d2249aa920c4292481) (ReplayFast.packedGroup 6 0x47c20394d507320e7c68390bd045207f48719300a85338a439f8e2ca60324941f78623262e0cfc0f2877b01721dd40b98c65167228249d094d102f653cca6e80f1260108a611494d5073e24943be83ef023e50a43e7861f01d651349d0950aa85308a4a6a89250efa0cfca8494d5073e24943be8229067e047ca1493a128ee379aa84d4432a115456005816a847b1f8411e55138a4e17e2a88c02100260392a87c633080607b2a86c61b0f9d36be2018daeaa173754a3a9509a8ee39eaa83c11b29e9541636a84630965540e30c84e50bde15baa0ad41518fd54068d5809aa9ff46ac8a054fd8e3643baa7dcd010f8233f2a7cd12d19b553de23094098c765022492d4d507322492a53c11b29ed24960b990e312492cbe0bf817b165d249666d94d5073e4e840b994d508360e7c49281fd0452529c5df54f78e360bd2a7ac71b260153ce09494e79bf607a2a53cb7519ba319459c941102f620f441d881b1052529c0a894e7025203c4980871b22594c0698082f4a9b320a441d4925823e535420c839f02e60834a6c817321c62492a78caed19aa510c9bb93dd11d9249666d94d508360e7c20c811f1a0e249410654e18b7a1494873c43d21cd24961148bbf02e6047ca2193a129c20f4c14f83df124a2bb43e094b726ed2496492912d27d6328aa70d4e119d953be15592faa9db085c10a82f2a9d712fc75247e38c7a1f8aa74d2d706b508f61a394970479539e05c80c503ca188465154e58c664d72a71c7910fad5386a148d08a9bf50a471154dd8e421c9c33a54db8a4a16f430c843d0ad106160c58185004d53661e394d782364d8ca67807505e153560b994d387c651f2a68ccdd07fa31929d7c7bb275d533ea6782f6a64f4654072801505564c9ca67c2f128c71aec449510d8c324432a26d18d1562030c5d5521581624852a21cbbf01822bb2a14d457007a005407253db810a2d126efd44d1bbe048609081251d594636060918ca6f705d49ed4edb8dc21d2a0b9d42903fa08a40b99429073e10641cc83ed16ea2efc6018edb18ca021408f824528c65174919945703ca3a9c310937aa853047c0b9820d04520e7c1cc8bbf0812047c6018aed18ca2dd4a1480c1010a0914a218ea728ae385aa57d4af1055533629685f8a997090c1c154c99076527e41481b4a58713ec27c84bf2585525e1a3869306954dee0628ca284af103c12b50f5860e4dea0b9d0f525ce43d41f6947b02e5500684e9268909718c42d6884a9803182c37d87c482e7527c87a81fd180205cc59d4c01845243d40fe949f292e3004150949101ee44b466f8cd728024eb2a4fce1f21ea07f4a4f8b38a98f20ec41481b0a98b24c43eb54c18b961f12a4fcc0301ee527c15090f507da07f4a48841d080a530441e886905be530e3828748a9834eb49be8c68a5e71c1497954bf87f62f72a5ecdfb025152ee20e8409041952e61a483bf083952de9ee82bca8df51bca3854b58e2e44c2170c40110ca21d417054b380de064aa58c2a1056d52be1fc886510ea190c17054ad80ce0262a55c049232952a631f81f8a94f0e5404281b0924312e449054a58f56002c8ca4fc9899a3f22a4dc61909b94ba6a4d8aee924b0f7c974892526e943d6a38840921e9528e35e87a4a9430fe42008c68a84f0ffc84e886503de0b7c3139426a883510497b549f84522efaa4ec6bf0f49526e57894998fca2baaa4bcbc117861f945de5495a7ba0ada7f0c2791fc124a641a8928980330046025493818250c2a48c3ff08022cf270fc40b27a538665e080c115dd383670c8e0d04f2387aa47c0c1291b20c4a45c861057552264158401213a4eb2a43c83101820a8443082b6a903191485954498d5e5122a36c5210aff18c42bf54418e3a5102a2fd0950261508e95081b8a5631824958541f8f56002c8bf541ba8ae00f4a0f52cfa8363ed49678e2ca837521c13a827b1f3d4ac60ad81d29d3b019c03582f089ff0f1c19a82c884530fac114839f023e1074115839f07d60efc1e084091d3908ee958841c845313fca2f823b0451504e3db83eb271a0b242f2833d0f9d08ee973811f041a101c1cc941b28461aeca36422996ea517c1cc823b25a213fc60183eb05660c5408f87c928260cf4005822918c908ee08f945f09fe0e6411d825f0016504e1f5816d25ce1f2419e9182a7ff3b9ca098098847713fc3db83eb2902047ca2f8d07217a4e540b692e70f924c1c9ff8775067a17742f082a90596460c01e80130cea08ec0428e2d290f383c1378e16a90b1c4c3a4548382b64c52a40c41928bd51fe229922300920b1a9ffc3eb27fe1f22a3ec407083951ee205841ca8f3004c012816aa8ef32ec0ad8aeca8eb48cc01f801702d551ce1ca8c64a8bf0faca2f946f88121072a35c6bb0e55517e27f9453823e5146973820ca897190487e87df0e3a1e72a20c72326454e561f58ffd8ef61f22718c26125a24e5435a8e311ffa09f48135433802a097a9f7c6b128661e92387c0c303a113fe387840709fd3efe1f0934a9dbf517c41d44ff8e1e102c27f4b0d87c2429a57dc46309f113fe38784190e1e10241e083bf07d6047ca29870f080a5104870824304c24b44985930304be4e5435a8075080a102427f8bdd16aa2c7407b944a89ff13fc9f78afb16f205ec77087d31dbd13fe586944b01ee13fc59e8b2f010a)) (q (ReplayFast.packedGroup 6 0xc8c2e88820a19b433492254d1853e0f640dd8c0318ca49141fc82fd1065533e1ec81592a32491286fc3d918ca0fe486f4863a17a0f4c16488630eba08bc33a54af808a05a2a4fc0e1058d52663af852d0625020666e808116e9523e49287c8a51b46ac8cf50b98bba4a324d9c52f0ec121ce3dd831107a5218e338802506251d6600e800f01cd0ca600e80e68103047c1068aed02e630e40b982570102527c19483d927e2095c040949f07ca071420382a50f6e0f4ca4782fb105642c41ec81bb080e1ec463283fd1c610ca61f281c5080e0a943db83d305f642f486190b921764cdc3b187590172086c3c3832913665262194c3d90652218c439432987b20564194549f854a43b4a7c54998c320714321811b097243a4a6e87bb2a25523e152811b227151be3b18328a7570f64a8f93aaa85718bca714081810251c2a02c46109694fe60ae8adca7e7084c10a8296a7c71024896c3a1083902065ba93e315da095c32d808121620f941ec93070f9217ec3b18159248a20bc438912d064d4f7e0af94d4a3230f940b647fb845a0384165476786c601148cf8fce810305cc0408c388cb7095c170c3e5264d0a8e01e80e681032bb412b83e5264e102420e838f0c860f640dd91910812095c1f282b319b6300c6328cdd140e280c3d7860f05fa0564922882b105e21fc438829f064e0c8c3b3876504360b1c05c82a305c20b5412594310cb602043fd9142a6f720ac418887510360d6c9bd812ca7bb05f40da53db8dc21d32665c63119954f663aa87a4a7630fa4a3e93b126c6529c1b89506a7630fa4a3e871b294e0a243a54157864e39ec3b1950d014505060ab8140a6870fa40b6533388225012993c40518c54c063598674a5d34bac9ee9332a5830fa420e4257977e095c576518d8eaa23ac3d24257823e095c1f4816d01d646341f4817325824ba40ad9215184d4ba60b983e9231a0564960ce7b0146485630d90d8904321c441050df8376437c6325191a9422f741fe8c06a1bf056417e8fff9066073a631c39d08391e5e2018633080e094c1ce8797107e24c420e83b707720e149fc82f28f2f0e7420186331b5e07b407881750f2e44e248bc3fb10ea42741ad81e9048623b607882f08f2f0f1c8c8425784ae51c21ead49f105d0c96174921484af336c5ba83d504ae2bb218bc6dd0e99095e5df8c63081223b4960841d076e300c12b9377106221841ef817305421d349ba86e10dba0c5c60f8c19010e524c07886431f9e4d7c97f91a0862f0a849bb883110c20f7c06082b702e6047c18b93550f2e1e0c7ff831d06363ad448b8f2c862f0a849bb883110c203041ef8173023e0564192831719ba100486f52c198060a84a7848ed881223b218bc3b1062e0ada476c41d076e0ee48c881f122710f565ba8bbf02e630e463283d505fa4b041c988ed1806528415090df25d14b0617e83d526a6300ca5082a115da437e1ef87af037620cc9bb43d587aa2efa718c87510fe0a7c9b1811b02ea0bc4121835a87ab318c1ea90e3081210741dc90ed26010f568718c6307aa2bc4718949887ab318c1ea8e31072650aa718c4091c6210721eacc63018205cc08f83d4a1630e4c6324c6382e630e486f838f073a4b04476caed177e0f7c0609377106220bc430887126a6300c150815911da0af463187c121614b061ce8bbf180652841508aed07be1ebc0dd9377105621fc896c2fd18c9437e1ce8bbf21c605cc61c8aed225a4ddc41581bb07be1ebc63294d105fa21fc779c29f21d938c61dc90ec9c330c341e94d7185922f460238b9d8d1e08fa5c5c27b1ff12d568f78dae96a305649534aa58d1e0b2a431d09b26850b5e16b8863023e510c9d094df1d51218e0b9880a85af0b5c20290de90170e5c61c42d785ae2a94a3783e5168a03045aa817316a2047c1c983d582b20c9675489171e410b5ea37817307ca202ca3783e502e60b5c5608acb15620e4410e8fab25463ffa16bd46f07ca0b5c1928fa3291d0c96a3783b507720b5c1f2886307aa05cc08f839105fa2ae44178871064a4f6c71181592a2e3c8255cc60f24890c9610e94af0f820c92431c173023e2e4c060950b1d52468c9938fab001600f4a678e2304f609b47fc8fd90d6a4ec216bd46f02e60f9416b880b9876319c1c88e1885af51bc1f2817305ae2b0455c8acb15620fe4122839105423bcc7ec8d7110164fcc43142d7a8de0ed41f2950b03760f54a388bd105ae2f745ce92c127b10b5e5c583f9048a3bcc7ec8e3127e60b5c4054bd182e6304c5e893df048a4eec7ec551f87b218240af81d29c3330ec5e08e19043a3aa48d18faaa6f30fec9bc551d8cba1e0aa8dcb5107262d52a6bc2a50826535aa57c0c1291a4ddaa47c17318262b2c6318b9d27b21bf410e948e9abb013c6ae53df971609140b98ac1172630f4a579376971705cc5e88b8b15724f7c17e83db043a0564a8cc82f10e20c8aa8bd233290f00fc00b8168a5af0604318835f25ae07b29f1c17318714b0610e948690170f6c3d782fd10420ecc405887921364b043e993e2aa1705cca84c395072e304aa79c29f10fd53568668326a8ef249c84d9244a89b003c00b8098a60305cc61e87e5186d24a630783e112524d42492c2cd05921dc60238f1a8edb319466e8791198d19668f7936e84531dc432c876c82e724941f787b702e6) (q (ReplayFast.packedGroup 6 0x8747d594e9a53a3c8281cc21b207152fe1f487c9260e178430d84fb11d61caa9efc61b0ee61f3a81cc3e902b20f643e493070ec617ec866832a9a533c3c0518b3d8c364c1a558c40302f653a2436d14b0d5e40e22e5cb3d21c64e8410082070b9630e4205838f083a0fa49ef90b08b9730e49d08201167a190420587df21c6545c2e583e9167221b41ff94be90db2bb43c68c6505fa4dec43a886c8b971e3459c951b15de319c60283f926f634a443e85cb107e1de242ec7af07fe21745658ab126f60bf43f98876aa37300c59c8aed07fe1e343078c651a5334a49bd528d883a0f9459c928d2a36300a946caef18ce0564946551b95da2176632885d177d545e87193272a270fa49efcb391806336c1ff913515da429e3079245105642749ac8cc690bb0a841ec81bd07f20bf43d7860f0dfa21fc42e882b123a4a5c19090a6967b30e466e8b3d2742081c1c793df29f20fa4a8982fd2a2e5042a89c20116714f7e1ce8c6490db20ac4369512967b4f7c9d094f918720804103951b15e22cf4634815907264a360bd8f21251a3dc2a8dc201040e2ce463282fd07d250441c99517907220744378aed2a270f640ac9245064e17ec3b187ceaa1320ac84e8778a9d353a4a0842d5a13a21d443f81e905aa0d6a9efd32707d253e29d4c253021a0bc29d0c08115154e1e17e87f2a42315e47af408182e60202435cc39043a2efa1b2c3d306ca0bc20a2c14507a50206435840b21c6020432087df0f1a48449ef4319aa12546a040c86b01020f9c205864122625464382951721c6484489a841d071e4e1c18c480b90162dd29c3d3a916724e846018cc707fe18c40be94df26ba05449c3951298c70f9c631551790d6102ca8b924aaa33188c86c5517a42202041f3932710d6102c20e839f0f1a438c9efcc391672300c63283ff27be4df2a89ccd50a16328aa86c475037d542e1fd93deaa0f102c92555038d261e0a18cd3a9063152ce1ce839f06250c6666a8c39177e2ce46018cdb07fe0c62a1cc0672872026aa2cc37b07a54f5e9cd94b2a42307f404050af845a42ba1bdc37b27ad0b5e3b4815f1bed020608f820d24220b5c43593070c36102c1f280ef26aa1074040826902e6047ca3893e3226a0dd42e18be5022e13cca2c84b5010a505471554598142540c04c5211823e0834435840b05ae0f9420e808104d205cc08f935527c60dd45f2811724221fb4a2c868f28755166040808528523352908c86b01de4d5420582d707ca0714040826902e64f8c20e837517ca13cc276913506e619143dc9507259e50ec90880850d1651642e1808f1c1e379c71983211875541e435935508160b5c1f2808104d205cc9f1841d06ea2f9408b92210595540e0219502a737007400b811c9e6742cc9cd85f89e3b3c74799826f1e21540e27984aea4231bac908943aa8e3102c1f4943b0d161f2216bc2d728e14f5e0a4950285af0b5c1f4886b02e6020413493d727c553c661385ad18614f5e0779355038a102c20e94f127ad540e3ae8312a5af0bf41fd92d685af21ac08f820d01de1ca416b54f18f720da41ba83d305d22f9216bc173010209a416b841b10d6047c10680ef26aa341c20593e327af1ee41b4837527ad53960dd81bd1535538e1f89386922f05ec48b54df836253640f4486b99ba05cc4358c3882cf18741f880dd02cd5346061945f2695531e03a90f290d721ac66a542b83ca48ac16353f184de3972476c3fd285521ae9f8886b02e60f94a6381c329f21edc0b68ca30a1653441528407083a0f4c0fe8b3927420e84201863306ca23b49ae54d1a7e20f940b68ca30a1621ac601840103fa4e8459c93a929c9532e07b935ca98f4fc41f294f902da21ac5768ca307b2030c285934b1062206c9d08130a75b10049d653f982b24fe25decb73043a2ef2951d2a3234645ec94e9502a9174a8c3e453f1a7e24b9ca7c544387fa18cc0bd94c703d94fc60b98c3929f2020466a8aed28862efc1ec821d26864fc465188310dfe522a435c26910d538c62098e30a983063c9b150c9a1924a5aa4fc61d1d49453e35e914ea82f141409853e182ba4c529efc83b10f24dea9d5c3fb080631a23f9c2a107ae1fca9bdc2fd0726505a94bc3db0f8921aea7c92e70101219e1c9832686331bf415083df0f5e06f494b82df10ce21ac42f891f107e4f840f783192981437e116949e95bb0fcc1e9486387b24f7ca8f4767a3de4e0a32dc3b105f6532c16d4257897617e2040c08121c6047c106865b0102095c3b38b7486bf0e4c1af4767a60e186c9aa83e502da05cc08f932711de028c3b38add158205749bd88630f920a9c3aa8787045e437a9bdcad715d6142c793476782e630e41f2932711de4c1c30d816d02e6047c9d5882f10e24dec3b38c02a6f70f641f2840b083a0e3c99393070c364d540b688630f920a9c3b1875529a21e1c10d90df8dba0b2c15182988ecf0f940b6840b083a0e3c9938c6505fa0fe41ec817319464fc466a80c30a1620c4417815926f6206c4388157269e1d9c16a90de9a5321dc40e92448cb72dd404082570cb62bb46949470a5570fe495554d182b20caa431c64522621c2c9aa871107ca102c3dc81c510c534a60b98c3929a2336a3b3c7671a51534630787af29a2102c1f287b9038a0f4c17d860f2162533c10d82c88ba305641ec81bb299e) (ReplayFast.packedGroup 6 0xe14ac18591068a48ecaae55839b0a001c53584911b0145de5359177000d485e90b847b090e369a90bcdbb08ea36aa8e4c47f08f6371a8bbcd7d08f636028b2c067248529ae1488d88800f0a446c48a6b051a0a0c1348006923704dc4824007909e0f141e58d631aea1a844448d4322ca23cc86b9217070a36541a9917723d201746be8d1b000e0d1625185911235001e6c280071af2127c6254007800201049398007239234ac2998d93068a462a90bc84f1aea459447990d7228e1ef42fa83d10bd6178c10992171b0a45d46be84290d7a453cac986931af236046c6867f1b25485e8a3838b22ea35f28b2c8891a861ee410992171b2a45946c2838b0b2635f4ac187a694d70a34141829104d21edc109888d11e236246b18d750d4229ac6c98693242e36548b28d8522a635e486e867d0a6610e42af80391a5545963508a6b1b261ef48b28d790da2236c35b95979b1e1cd46c052178d4229ac6c986d10d9e19f46bc959322a636146c092172b2b1cd46be86b91b1d564e3de87bb0426109c34a86748cff19fc29a84cd0865564634f86a11acd563e33e867b1b69361e26686811b0e147253dc691213d29de53d8a910e0229da53dc6ff0dfa29eaac6c6af0d760a62ac5c5730d521e4a500c31f140156260ad83d52561561e20587deab0b05ec3bc83932991242e25c890a8ee30cf43b85583869e47a28b9c6ad22e540fe7d8903f2b030c8479745d1843a174261bc61909c92ef65de8c36aaff08741cb8faa97672ecc3808c948bcf179c3294a6faafe29bc2808a76aaff143c2848c74a9730f8ca5c4b7396e630da884c2771f6d10ee884843a94d314342898a68aa2b005ca8a423b87ca08eaabec3c108392e163f48b84aaf70744abcc8d10c9955de1f487c8a3cf17f431491e72629427e30885bb213d554658691ef03d953be92291ef26b1443e038910ea87f554427c440fa87e103a387c60d0e1d4f0630093c0960300dc580533187b24cc24d9c11329dd0c4618889b2aaeb0f341dd82cca63318ec98c52ef87ae4bba97fc07725fd55ce8e184b30b9121ce0e38872aae31644aac4fa18c763e82ab7ce45090e399aab6c3dd03a955ae1da8386a51f08549474ff39c5209b47ee4fdb9c4a3f6c1388ff2966b18ac3168629166955a68028e2908ee402aab3c5eb09ed55962ae949aaac71a44229556180ea463aaafc30b0eee1d82930c0f724c155762f585f509f5556e31d859caab301dc23655578d8219d2aaac049089d554e2db8c8caaa34d6c2364fed84f609b47f653bf8cea0aa49df554f8cba11b2384c5ef0bc215b2207d0f90e124c2a0c5d2d104c6103c0c58fceaa9b051c0b5553d842654f2aa5c4b3084e10fc33a5549a59e0cdc6c48ced04ea358aaa3c5eb0bea13d2aa2c5b714e1550e04381b6a5670c2c9595541891e414a87ac1c521e954fe3018918aa7b085c164553ba3be13829dcd3b90b4954e671482711fb954de345868f06915486a908a70aa6b1a34917553382b606d2a98c405080e4382a97c6030bfe17f4569552d87fe2f8a27fc3eb09fd54ae6ec95299cbe134c72154978bba525aa93cfb31fbe09b471554378c3e1372184c30907960c2ca1b55258c421372a91c2670b353f0e1098fc2aa43140453c5401a802238206cc0d9004d4fa6021844ea74b1dfc1a4538b8c02180c2ff8adaa5671ddc34145578b5e16dc63d400d801a002c08e454b8aae152a90cc3eb274946d630086030bfa2b8a7f4d3e920753f0e10a82949f8341a483d84831cb5342e6858d8a9f4b0fac9594fa1a43213d2709c3eb2369027603680410139384641b81ec866f0cdc9c54e0d8f720c1c7e142739c2609cc708826f04f63832139ce1304fa09cc7064e119c2209d47d04e139c263e9413582771c193e967f4826d1c7d384e7e08fa504e2384a5afc5b716bd546e23686670a61501e347868b23060b2c1648045280d544e2d985b718f10fb61f681c3277b42f49de83d2a9f3199c32e8780a92f178427a548d8b662cb2a38c62d03dd4f3e75782b51f65326630085ff0bfa32629d0d0a71c5606a4794539d86961d54974d497279d4a367bb8e2b033a3ca2896c5af0b6632da853cff71c4606ac790457b8c5215ea78ec015273921ae33886690f510b561ff81bd05a9217625c80db2239202e33886630f0d174606386ff291a4dba2e5c0c70dfe4ba218ccc392742081c40585cb081621ac18c83e522590c662e5880b21c619049d0820110d633542058319074217441f4928c8ba3102c3ef878d16ea0e8418c94e527762ce442e85d118052176a45947121b2186c05193f91e3917461ff885d15de319c2e88bc090d74e84103880b0c8244d487193a10402102c3ef886b07ca10741ba8b39214e436430d80a327f2331c0be8f04a8b30ffc9ac486b9016438c9d082012a26172c40590e3274208045ba91351672429ca45886b15d9429e85383ff1805429e57690a719b54e4e0e2945903f1202e405820727411c1ea08883d10d21c1c1229393156152fe15082dca073101c08691588ba3087415082fd0ba1202e4058c389a53340c8d184e0901734a42e5880a96e70e5c5b94d2995da33749d0820129f20fa469491911672328c201860d248a40e4415909d26b236bc66380f10c760b2415482a5297d34a657685cb29f20fa4a458b7510d721ac0ac8d28aa2f))))) (q (q (q (ReplayFast.packedGroup 6 0x35e46c08d8d050609d433f80a71b121cec47d90d711e6173c6b142759b02137413a82130ad21a3c0538da71b861334aa387bd0f761abc4f286748ad315a433f455980ce156233fc2751af915a66c6884d19da36246bc8041000e29ac109867f0eca1a4c6c982130cfe1d9434985f10bc615a46c084cd0e76137444887470d9e3742448c8910a6a3612448c0071af61c6c64a467f9b02133439d80410852137414180070f7a1eec2f185f10426363c35c86750d2619fc6b788911ad615a429a874d192922466b7806d0bc617c425192471a4a15bc639467f80da1a846c9867f1402361233fc8910cfd29ae0368a018946027a426cced1b0213741418a010d262132448d0d71121213639987050bc617c46bc87471b26133463a84a3109a3612500cd810e661c1421484dd05061ef43dd82130cea35e43a384cd08c631d2448c8f31da921362b486cf8a6a325213acd811af213743de87bb0426213413a868f0d5e19d46c684cd13c91466099945684eb35e413a84cd1ba621346bc8275099e1b3a13acd8909ba1d344268d7908aa0a0c0038a0101fe09d4228888d1122451c45a8a6b00fa2b248ba85190e7635b2535cd8d09661cec63a46cf88aa17d42f584f704eb001c07f8d091ac61b3c003827519da019c5354ac9800e047c67680670fd929ae09987ec940317d4ab349d980be499247ec6af2a8d1b3e3678d7890a3480c865885090ab17045ba48518d3e1cec93f46cf9b021b3c2668d8c909b1154aa346cf89ba001c5b44655a1a619322b3c1431cf1157e007800b06e206622aac04b1fa113762fa85e309b90a0e141868f08de001c1a2c6eb0dd20a16357874885070d14142828313b233ea1a2c283050a456c67a84831b750a1614280670bd60a0c2fa84f6850b11bc0038f12850711bc1418ced000e46ca141c6cf04673624053c2130d1e1e02003c0070ace0a1411988fd0d82564c14180a7159233ea053c48f014d0a0e67783451b6108ce6c085670abe084c119869310a108ce42a856705020a1413482130caa363447e86c10eca564c33b823304620a0c6c4873b0d9a23cc86b88fb1b2e068c6a3428380f209a45358283109a28046cf8d971b4234b439d8554940335e46ca8d931a561d44500428380f229ac1418d9f1b2e36846ce873b1b0529ae21485e30be2050c0139205079e17d42c8918f233e044488b48fd8abe35f247dc02f240521466be87658f7a1eec21495568cab159c14282810abe215434c95931b1a195439d8d888cab09a432a8d971b62369c34e8db70346351c2cc88fc8cab195401784cd086e435c47986d11b11157e0038ced0ace0a146c4856704d21ef43dd84830abe109c34a916b0eca565c368455f8ace0a046ba805904d2473c2af484d8b2621422afc8fb1b6a06bc0d481a31b5a34bc6a3855f109923f63dd87b90d7e0e043d648fb84d2120c34f8059239921463dd87b90d7e1e8a2b3c5671ac51c0e3dd87b90e05159e003856719d91e2667a849119ed1c0e35e858f0f45159e53585670e06120c02b91508e07159c42788f110ae201c42890d714d61a8446c82690f761edc3818c112b2623ec33d8d928e071c0c3c448fb9b021254aca86cc8f13563c3c48495091e36aa3c4cd790d421b3402b802f267e022c2858d808acf29ac2b386cf892a36022b3c26911b229ac2b386a100ae139c1088d790cfa1c0c6c986cf0cfa00bc20f88f311f2435c403933f23e23d7404584c30a6634ac025833b02de04f43f780f30176346c1b18d088e071eec3db8c108acf29ac46c82690f7a17d43dd83d10bd6178c3db8213084e1a543818567229e36544078c111b25159e3818d7d2336364c34a87bb0f6e0cf43c485670ab634ac0d58d848e07564c02b88f1228e1c0c6c786b924ca35f2381c4e705a6220468d8d810e6a23e440388f311fa015c47d917b0566564c6c686790dde43443818d7d0986118c88548fb867a0cec6c98d2b0cf600b447d90d1011634246be811f033a01cc3d581f11a85304619e9502959312246e549d993b23702535c8d9051e36224ecc47d1b9524363db87b9191632343f28c8491b30f141de841c91131f944ec4855800e33b23c0c7bd0f7610a498047658906016492e4345892a36aa141c1af035234ca0f9c6b30535053e2ad8780814f121c67a40078f760f143dc83cb05060a340038a6b068a0e0c05394a3029e0f2c1e283830bd61ee42f8859d0f4d053e237838b242e477c1c592170aba35d4695819f1a85029e1a28a6b000e11bc146828304d2029c0a792170bd617c42d28041077a0f2c34a91df089e454c299855d06960904a7181f31b46354c0cf8d3a83e70ef41e5834b078a0e0c0f98d651a8a366469683590af230440ac8ac883e756440f98d3d1ace34946b783550af20c7c60841f386a607cc6a88d211a9219ec18f8751121a47a20f9c88910aa22ec0f98579033e34c20f9c3530f6e067c62f8c110f261d9469c414f8bd617c42d283cb078a0e0c8e48dbd1b32359c6a48dc506a24932053c345000e11bc02085eb0be201b4053859f2476490caae40a7868a29ac003828d050601b4214846f00820f3c2fa83cb0be2084c90f809b026e02dc013813d029e23646bc841f090e352c6b48d9b1a2234740308889042200d405381f291b31a5446c4345800e11bc1468283078a0f2c034917724a2) (ReplayFast.packedGroup 6 0x9400d80130042137c4f2871b021614044d589d1109a4a3c4c489710cc6009400989cd132234cc4dc82411a6205a40ac8f0e939b25fc012801b084e27040c9941102f60e5412288391eda2ac440e84cf074a07524cdce77099e3c224ccc16f03c9264e758826f1d4d23f647e80ca93230f8c551488981861dc62d989cc8e071c6c0654671843a3a5a334c62b1a4113960658b591219137e51487e71441032e2158427019650dc4c98c108197137c4c980cb0ee22822216c13500a10cd688287de8197032c2168a6b1411032e2168a0913aa032c26f8671143651e42f283e92aee202c39484df08161ee4337802105620f4c19a833118bd10b61058a1b0ce2137c21684e525aa19a450d820c8cd319a426f842d0ce2286c06584e526aa51e42e185c92aee164c4058f951e9e27fc1cf819f207519a621684df0ce2286c27283e902da27944cc86ff14251396a888c110f7218e4328842b084e42cc2728d8b1322285c4cd86ff13d1032e59e8a1b0ce2137c21686690cc610a42138aa12a2230dc4ea8a090c22170444487030dc6032a61bc42b084e30da550caa10c2230464ea8a08954329ac1058a0894d74c1c4ea4a1b9436137a338c4df0ce2286e3208a1b14122a844eac9d514d6285a4eac7eb142519c64ea810b09be1ca426f8671085a28242d38c1112e225fc301862d0c993046320842b085213dc07888e1213a26ac4bf83ff28e119c64ea84df085a18e4214801b085619c427b49d589be304410289d49823254450989711412004c0108a6b2322039c75680c313c927fe33486630852006c009842713fd29ae3f58a209327137c21689930ca230424c9c639085610a427b801b13aa19c609a865100a21c0a26fca130ce223ec4c9811f0ce210ac213952509bd264e334866f0e5610a42158951021a13dc31b8a090fd228a2338c9930ce2177498349ff8dca4e7a338c6690cde1cac215842909ee04343db8a6b2166185455086710419172e1ee85ca90d7001c1e783bd059119c6214842b0c86046c27b442d8ce2047c6a3842713fe10a425784b10cd2198c372828b052628a4214842b085a2754320840b26aa13dc20e81f1076e556c1c1886a9a8f271450487e9142519c633889fe9a8b0e7c20e46718cd2198c2148427096212bc372809712a1137e21584270ce2187c8c8951109bd27fe4ff89d09a8706a47864a6f8c0634824fdc19513f605f476e4a6994de141c5344d3d8906390a69dd2b102b6508a699c3f316ba48544054c11838a3042468c5b30c9a23449584d31931226e410e89989a4b18042ff89e89a43193446893309a3b20dc3264d1b87fe53ba67bc17f2b1133be1ca821d05fa533a3b2c429085619043b24c95817255b24b2c6030bfe259263ac3ff299531ce20c83d298bf4f9c20e4c118f7252025aec3f30f912d6630f9324969f547c410d2cb0a810c8e4108322959324b40f24aad9bba39242678e5e95470e646ad4a2d87c628b2550c7b70386188c8594a2d860e0e641a549e1860e0e64202838293ab10a400d842b004219048719154939b056cabd49c5a47e2714214801b085600842ee84f711d21c6c10589cc847f0a4411f49c5841618dc214801b0856008427b89c521c62736102811c938b18dc32986151327264c50b89e1145922264e289cd13aa1bec6c58703111129ae00d801322fa014250dc1c30c2e1c0a4f0c7e51441264e50987e5145126464c889e10e02264a4c8c6fb0dfa2642507c6350b392806203915893ff27fc2148a0108e612148054a0193fe10a4213900308f240124ffc42713fe2802506c6350ca52806214900c93ff404c2389006922318f42fc490d94421f9c47ece1f145119c633786690cc619c447e89ff141e283247ec8fd0fd21f9c50b48fd94361fac51648fb8c264c92474c637155922462479466911f3efc06192a4909b10a4213933c821710a421586430215203e41788c30a7d042e08584f68ee310a421589e50a0e190450987658e2e13d2381c7b90c7242ca367c03d276d19fe228848712210dae1b5927a8bd705740ac8aa28b9f2d3c0ad8aa08ad3014c092849501151566238888f1f91138e0278007248223a2141c7e7170109d664687e71915029e39c9258813b2dfc3f38b7c800f36046c680a719da001c13a8d03079e0ef4166809d04ea001c02785f50bd6156427b409d800e09d4681849f013a036c88542338a1232a2053c23304ea564c14180a70d721d1a141c2752b2623f413a8695084e1eec10993730e8d08ce2b4807d04ea564c27182330b9e23f425a82828b9f1ccc6c486af1b1d138e2b4807d04ea564c362873b0506118c25a428384ea1a5414180070bea178c2f8910b23be2d74271944f0ee21554927456984ea564c2e786bb0ad2126c2538699000e357414186cf0e7619e433f86cd11e2451c6be91751ac51b3e13a8569094e362233fc07d079e0f441e29549289d173e13a85690936551a2b4c07d04ea564c0038d5d0d2a0a0c1e785f507a20ef41e283cb0426442c8ef95650ab60d2c2b480a704661d9435c87470e7655245ae456984ea564c14195470d5e1d3448644dd8b7a488a13ac67f014e3624109867f0ad21d943498677000e48dc6c680a704ea01f46c084dd05061cec6bc84cd11f6435c4798d930b9e513c1b98d950d3a1b222e7cb59101e12dc3818d948ad3)) (q (ReplayFast.packedGroup 6 0x270c1c9817b0046006420481930cc918160088605080a101c4d0899f08120064011819302f6101420389a10726199620c8f708c0b00442028605137a0fdc4da87b1037a0bf43f989948c0b004441c8405282226f21fac8330c09085ea30882a84271e447bd40e58a92482a00fc5c1247d004600882130f72039400f8a0481cb084c3db8a1c803f1f9c5124011932a084c008801f0416082407289548427004410b80190432007c10983e907ea0f4c028816d01d9084e4ca8d6d0426085c00c821907a6070c6ba805084270f9c1f18d6d129a35d4332867304261e0c6af8d799d6a0ad47dd4d758022007c09c80e49adb35d420d8fc3130e0f8c6b64d75929a199410a82170ce6086410983d3083a4cec4c3839f0f0636446afc7c1143925366c590bd1abe25326b7cfbb1fca09b4719495b890e3d824a6c3e707c6253420d89b5072e008c00881691ade08744ad8f209adf084c7d54d6d936a106c10a8213072e35a67d58e2304da3f624a6cd6d130e0f9c1f186650ce6106c3c1894c92db183ca3b87c4929b25b450e89b51ad225345024d69842635a40ac8d6e929b4fcc4a6866b0cca025c37187e727a628926b7cf351eb60c7478b4d6d842a084c6b689869abf362c6af90bc9adb106c14a4d5f87ce004400f811f01ca357c7594d6b87ca54f26b4c011004608240b44d678f220d7a6b2c0851bed28363088a0c9317262c6b28f4309123cda6b2c47708fa3ce24c5cded1bd611c46f743f583861edc1fa90bc92b7262c0ac895a9ac70ed41c14d5f92da03044ca435f85fa0d7a6adcd5b21fa17742f490d907721bd26adc3b5078243642f086f49ab31e7488f4d538f3617aa53bc2532235295e03780771259293e53b8a4f14a61bec52b4d519b4a362a6a5cd4b1c0a3df40d48f0a9a97352c6f781a31e5d352e0cf819d1c7535260b98a6c821f0bdca76810e802b005400580e69a8f18ec23091a09a670f545864d318f5e181c44145d78c1a056c0e88431106220bc45688c309aa175c29f4d2d8f361e5433a4d258c5a4982691c0c1296e207a684d3151a124d62690c4612ab5345615280d102264bea687c6392b0d2f7e8718bde9a1b53240f648219042074a685c46109ed2d3e304815f169d212e0be884a9a13230c41d4c5f8e461c7433a475d8d621d7433a435186aa0d447f343539ef60d4c7b54c41a38a469261bc47b0a2a45849324c11815601140094b9980ce04cc91c4b8f825242540ea4b598a4218a42be4ab18c5a384432647a38f5238343d1401380264282551c01324312a8600993be94d7004c9de43ed80260fb2514c01327bd05860098160830b004c0c24a218026537250dc0132585285e00993729427004ca2a4a09802651024ffc013289527ee00990a893df004c9e4410f8026043a156c01305591e76009879c93d3004c95a49e580264cba4eac0132645058e009816293a3004c96f49cd802645e24e2c01322d51dce00987728ceb004c33a40278026009a4e0c3e318bd26e623d8fa913b126be021806d093e11b42d19347089d26ae092915e83ef01d40fb837d21e11b2e34e867b0d9508fe020823e931315748fc4983808a3f524bfc13703e250e24bac043089903a6074838704bd25c60a1926292cb1eec2f187b70be21e0c3c286910ad525764ae8965171e1bec5ca49658e021bf4610495d984a2e6437f8c40863f001c4ae8d591abe0c7c691495da2ae0c741908d2c92ab001c6ab8d09056a36320a7c7bb0f6e1a440a747898f12125424b8dc692a30544953493b807a01b490e4935800e358c6ab826d19d9243635887a291fb45248a148fb83ca15ac2b680490d22136422741d182b607423f1c013059a0b2405590ea8bd7102c3f14347878e0ee41a342bb843a0aea06cc013019e03622e7c5eb0b9d23a6009934100a1213600791a89017202c4268ecb099a3b0a426c4d109a6414a405d07d1da6133c82f420f841e1a2401d92e48fb718e43ed467f8cfa19fa3b2c085025d137e20284de8e070e6488d466f88164b02331c407218d0b06160864c89cb0f7495844df87323d9a215c63b0b4910a67fd91091c5d109e201935885f302149ae40cba3620be41358fe080430ad480b4013804228242148013085613d43209497260e137a012c47b092a3902010c01311d1006e7f98fb0802700945048209004a282447d89e509ca009450489c50026109c01086510c9e082c073801b1a1642cc06580c7018624ea065c427019634542668d0c89cb13940128a09138a004c01086510c9e082c0738935003625d4213895d1a161c040628d152165006e00d805121660ef41e78007058d13960128a09138a193c328801b002600843db92e3216603b402842f99fb209bc7fc410b8a42056c17c8884819727146878d110ca2193c85940258cc6191c065820d019623f43f38663021610a4012801b08560084973895513061c0c08e89af09ee03dc31d89fa8197032c486871b03fa10240e286430f6e42cc30d83e90f6e198c2728647002655dc337918329760cf4699466f8cc6191c337802105620f4ca5d83311015198e10080cb0eca137c27288fd0c56042c33192e712e225fc42685b3167a27ba426c64d1a4223844dc909d13221de44e046639a4a4b9c4b2410b89ca042c4f2850912a1042e065810b0eca4b9c26f410b91fa192427280cb0eca) (q (ReplayFast.packedGroup 6 0x203e407820912c124fe1d784990b76228c45785a70a0a203c49ec20912c522be76e89da914712642dd89ed0932169c451880f2686287a454c6090932169c4d448a3841225ba445c0f7269d04be1fc817b01ee04ba24ccf170c6a0ebc21284231282082424c8653041608542fd8615040a228c0dd88a9126e255c4a389530c661ec44459364915314144bc89d313ae4bd4319840307c23a9a451cf0912c112664a08f17084a108c24c8205041624cc49b89570376183431984030f622214758882b02f6491449f8991127912664a08f170c6a08142618e1912e612644bb888f145512662618973083e109421187b1093206ec06184d5115222bc44288350c664d444c044998f620ebc20f84250842108c4ac8961037a18cc0438885114612646d285b512cd250678b84c3075e1f34105820912e6252c4a0894f143e223c4b7494b875e25ac4e58e1f1295272e2828e1f139525ae3e684c312e6387c50a894b12d6223e20f8423111d3a7e25d867492e73a7c4b9860d13cd3cc69a38add021304242164f2f93f216c44e94f1b8092429278bd36b13c53c4e4538eec825f539c0974f0d8b6227da784c50512653bb620f8421010e126276ec505138d3b5631988849cef1134225800b2a9d386e021806d01352506281850b1281386630a8652901f183c20f842502b6203c9b24d97917e14f2698d2cb256126a620f84251c350ebe10283af12f92566102820912b11f663e68956875f0ebc30a8e76875f0ebc50f801f13ee27b431881bd084a108c2d68d311c310ebe1d78a1f0f5e18d432985df0bf61184aad81750fb2100c3198eb08fb30ebc3ec8215135227ca3ecc6350ca6118449685df234a1784a238d970e3a1f6409b8a7727ea1a3425a49a9875e18d43298461125a03c42ef955b02ea185c50f896f26ca20ac84e81e907fe26a48718a269d6306f421284230bb621040f64e19919638624afc93324c2257c394930e9b2f118491f90e3226a177c6cb4ea7837a109421185db108220d40f7812303a93a7e307860b12c539de1d7923e9c7b109421081810afa234c4209378875f16fc2d389f7075e27c43e68a269c37056c29f49f18c6238644698841084d0ebe2df85c11c3627dc2d38631075e38f44f8860f1ce708244b34e3d837a10942118d310c1208244b943af8c6238644698841037a370c1d793589c3716fc70d863113ed386e46585a713ee3866212842102fa15f2708c085072e06e22e6c3e322dd150e2a185cd0a8d383616183369ba305cc5464dc7854a0edc18682c92176011c013482d818620b49304dc587f24bc21afd245285a0d7a6e1c423084a220a6dec073213136ee30a87ce9b6f30e465d876919b536d634587551ad62cf43c34d8d808612ac3469249268e48ba194c045065205aa344c03b0d113526206839d2521323e00791b89833352460c4c819902320c3f58c8e99031fa43f28c808edf18dc936422786421dbc1134011802236326c7c0111b1d29de0088a7695bb004456e4c11802230426acc0111ab1317e0088c5e9a5b004469647e380221f8a06cc01101b1004e00880128f0300443c04aa180222a826d8c0112a9536b60088f32945300445144161802205820c2c011030928860088a209437004450d4a178022285a509c011142528260088a0893ff00444ff49fb802227ea4f7c01113dd1e76008879c93d300444f449e5802227924eac01113a9058e008816293a300444e848db8022236a3b9c0110ee519d60088674804f00440134689a6921a2474f406180c247aa6d5c1a1035637f2047c08f0b89369e7d38da71fe209b47354da784f609bc7104da58c2248fa6d1c37d06ee0f4a6d0c30d2611367e34786b3094a1ba23aec0790eb9367602184a91dd9366e9a390ac935711f44d54d998a4e242a6cbc92d120a16726cac61b1b271a2c3e34d91867a3c6a1bcc2c505860de2007c00f001606626c7c1c713a255d26aecd5d09c1363620682a505e2096c3db83f31b0a27440e38e189b0b0fcc85d4d839e62067471e402180423ab24d3c5e9134d2d662d48b5883a318240e84891890e22420c5c0ff031535f620693a88ebb001c739401f8c22007a10cc2190eb935d601f8ee69adb0f94a3e4703880a1c0a4b8c04512e1276623d89d89ad71a2c8c9423f8d1e08fa6abc0071aad1c1e1fc870686cb10341b2465b8756196a6afc3f12855286e31d8a1a83171aec0c54aa1942e2a82184c3c9061134ce1ef9374866f001c19b4c63880a318a620c3fb26f527fe20889fe95bb4d1c2f681c9038e11ac06c8027088e451253bc63d1a5a1f7a512cb7b0fd22e0a50ec30f0ec1283629285bd1a41281631d94fc93870a949c049bd81b60b2a4ddc7b715b926d61f99336802335ac00849a78bde13a42cd49a18c5a386a4cfc3d9269526562308c40930f3ab439e8eb292f73494416c0f7105925360ac8d328f4b4c1432947678ece4dda339c521169d19ae1cd8a768ccb1e348d246058c5a1de210ac5bb1419008e16c8fdc803312c414984ae8023004420286650c0a101c2048019004619ac1cf8193042a261c4bd89a7048a05ec7b5466b8ce6004420584050cd61e943328409042a25341a9c99506a20d4c7b8435186b20d447ec4995a0020d447bd494d8032008c0c94665802210144de4605802210244bd86050022102c4dd840b080a) (ReplayFast.packedGroup 6 0x10549e9495fa9123efa4a7c94f018a030c557494f9752030456a49498fd6020249ec51319351a0e3d38682910f08ac4e0420f825e333a06fc0df041d002606f80088ff3037c3fc47f581be221a3f7c0df0fe9195606f87ee825f15ec49e8949025e19544a7871b26d644543b7494f825e15ec32a89490c6e253a32ac9490af604bc4af857b15d2252409782051512195470f8b3317724ddc415909d17fa03dc9d69493010e31f232ac20515120f943a4874d0d5e387c599861326d64da48df85c5017211149a886e910564c9c84e865492bf1d34309936b094e46fa4acc549121504be4ac812e9273021c9ae412f927215ec4a48a8915d2081430987b92266343c391871d025e2ccc4af89ff087e46fa4afc4b90c6e184c9d38dad085e02e49a8882b213a2ff44b08c5c825f15ec4a48a8915d208149b586130b8a2ccc09789ff088a46fa097d1330e3a1c8c68787b9097218dc30993a71b5a10bc05c9351105642740978bfb12c2316a097cbfd18ba04bc63d4957810e50ba4a4c9570af62ba47d18c9f15123efc061882b213a081470f89491666258c4af49499f7e20c4430894917f9258e32a83e10c1e0f949938bfd01ee4eb45b88085171d195632a8c6117fe25861fd937c92bf2e249d68bba92af255c4acd0e31271255e5448ae90af6327c1028ccd1f7e20c445680c30c1e142c4ab8bfd1666175441649578df651924a9c6070ed24a5a4a7c71b29fa1d2c6de876e929742540954949854234ca2ebc0c30a0a16d42eb4115882607141f582a526ae3bbc9d7886b01c227a408a810e928f021ca0b494387f625060bd893f82b6554249ec2090af524e666687e519a124de6d789339bf604aa097c0870a2204ba469c0e327951e8e9d787a2919f1f9c66848cb8a26142464e48c798664cc457344df89be334a442d1ef266115ee4428a890af60202442c57b106b333c3b9c7eb199919b60bd8ab08af715ec70f8cd085f303dc1ff82f88cab4eb4a088bda8b4708ac85a81d9138115ee26f8cc68a7b05ec62e44df8fce333a212c4df2ac21c0a211d50926dd1086a858778883f2d749ca87750303285c55086d50e85057e348844a81bf037c2d18603084610940af8a270c5606ec3d88885117e15ec41a86552686278c20f936f132e4c1c5ae861b0ec627b4465853c82bf06040af87171421057e20581810caa1dcc2d1842112fa18b462f86670cda176c53b89ed119e27dc0af8e3d0f8e26fc3ce819a8843102c0c086550ee6168c9a19355167a278c3c689330a0e108444789f68843168c3148420911f1c7453b46f58f1a492a0c0c7730dea1d24447840b01de4e5c53b8d590f1a25f44fb8181137d223e51388d30b451bd632a85a32686356cabb93070ec6178430d86f5055224cc447862b118d24ce46585a2918f037c2d186030376107c2128423111e1ec44428d9713d9223e06f85a30c06107c21289eb13e6267429e92cb26dd1dce32f865d0caa0fa451489ed2aee057e06f85a30c061d8c4ea815f136d195632a85a3143e1fac5084655943e168c3f38e1f144d176e30d87730f8d15ee06f85a30c0606ec21284230f6218ac2ed442181be168c3018425084219542bd41818b4618a421284210301057e0af88c7106a547a2a2c70b1ab50ebe9c485250c8a223c5f2415f81be107c212815f0a89037e1d780df140d1f6623084b92889160e31f89e503f106060c09379225e160a394c5251a8e12e48738c11226d037e4b787d90e52232a069c0d301be009a453c46b2ab51ca639488a7143d232e2d989ec8e531f9c394862d0f5e18040de8dc310721fac4658d25144e387c87189a4919f27dc2d489ec8fb31f642d187e7119d203e30e8525101d233e3ec85a312de287c0fe897d2686233a469c7e91421233e4f181bd0c561ec421284230bfe2214470864d0a12232e103894e918b096433a48af82ea1692454cfd70b4921063cf884126651f664b787d925ce287a453c61d260d22963888d52911f13cc2d2484189d21692407c5bd0ad91f6651385a30fd6387c508472983fa25f22d1c3af140d15fe036954f0b4512661228360875f1f6424c83af084a1084104857f13fa275c102820b130a255c318817d0b6215f446788d3114e210477681eb2706141428880f1136227ac50c863729f915fe102897d1a1e1e343e68499075e109439489f91e5e05f42bf83ff21c626b2394c20b226612641d7880f139225a44a4860f010e387c39489f51346144407b888f28622774451c0b926d1203e1058d0f0f1a18c43d781bd084a1084211817d0b06232c46988831082183c4af47d989320ebc4e789f71e1a27c4102897c8933082c45188a50c1a06ec40784990b76169c20f84250846251c102815b126e14fc45f88c7106a4d94958895307523b543ec48a59146203c24c85bb0b4e107c212820b1286251c304815b0a7e231c41a936509ca254c8c889389147203c104820b1265203e24c85bb0b4e228c457880f118a276c77688a5118222a449e48c5901e22bc24c85bb0b4e231477688a5115639cc20f84230186183426a48c5927e231410488a912dd24fe40788af0932169c789480f893216ec2d383af138e4b5440789d2915f0ebc24c85bb114622bc49f89410a0a279c10492e312c6263c45492cb09c925061d792d513a524fe1d784990b76228c45785a7127e)))) (q (q (ReplayFast.packedGroup 6 0x4c9c58c8fe101ba4b9c43589ad0c5a1e0c11582c3101e149430e949f02921bc464889a7051a16f450d480f8466203a0a4d1d1207a18ec292861d0de251ac0a4829a901f18b464c8f7d0b6619345f588e117c2518460641498c760f940f0841913da0f4c62f89f9296605242d24783964e21ac8e883e5264e2c6481e81fd0c7608ec164838f073e0aa43c1872b03c20764234958d00fa27b48e285a70b4a05d4a7f81b7101e20a464c88e5046619327f0cddf07ca0b2c166828d2af92c9e0fe83e52a323f240fe91350c76102c3ef878d07ca546420e839f164e26b47f080b912f63f963168be108422f52499cd2501ee24ca7f0c40b0e3a29dc11782ca9fab16cc5584fd1a02a4014a86900a984317248094b278a2614245938c6b184218b42104889aa5e338c6548af3111232fa5edcf6d135a02147e1898117b53f267b689ad04663f0e31682f91f53302c3f58c089f4f43643e4861b11d53df666087eb197d3d9e9c58f7d0fd630246358c3f1ece2bca7becc0b15ee31b47b38c429edb2dec3f58b809ecf0fe41af4f61863a5602548c63b09da2a426e3c25b1b8e23a41e949fd854a0f944fe4f5d9402095406a4f3580de43ca799d339085d3cbe31d8407054a0f9462f85f91e66046427689fb1e5e198a799c63b21d2280439394c724261692797c87321e652742d24337866e0b1a5f8c7b71e5d0da61b48bf09e5f186c75249118f722442444c62b11113c5e30187709e2b2e04554936516d9275e7e781870b0613044eb4f13896a12c4346914a9d0b47fc7428ee6970b53dc5c2899496cf07c45b34f0d88c218ec25a93f52892483a699d2231a652d9e1f2806f0f952a9e5be8aa71f7e2d9a784c66121813bbe9af940d0b05281e0f98a0726553bb6a05820c93a71fec4e9434784560d1c85a4a07a30e0a6c3588a069dbb010c01f856a9dab06447534e9d8a563a720f9d0e103e5210631d8eb109f213dc8e285a510821e846484eb188c224b2753d35f041a03440ec8da1831236820f9c1f3140d3a763cc8a1c940f0a6c5038294984b0a64ac690f6984330943f58c2094670a3451982ca9ce70a348c14e3d845e0a626fdc5090a1e31da4fed0cf13fa0b226e1cfb31fbe09bc80f4d719ae20b326d8d5391fe9321e3238c81190e1f9c6444a15942a408a6d2c4af096a010c9ff4d9788d21abca224d5f8086558a5c2cee70b324a0a04ec09d0fd62e126adc6c720293566a6094d69aa71fb41634d3da742429c0d781ad1bcd34ce8c18049059525a61f284091f9e061c18989689a3b4d7c1064cd38be6317a65cce2b034e37f2650c1f1041932760e39102986708ac9e190b497db005474d4a1b8c764c642348a1b0bde51ac61985a497af2f8c2108bd684bf438498192d104be4c2ca074beb8c5a34746924b6397da1f9c5f54b6196c61f9c5b04c9b810a38a2648c6f10e5527b631d8a1b134e0d0c4f684f698fb4e6c006816e98c33a749104c5f8be252641e94bf58c0217fc5fa4c33a2820a6a5ffc52b29322fc69f2867497b7144c2848bf0977703740068dde90cf0bf40ac88669753125c2458e4291a3180c4684b898b6e2ac25b8c5b30cd92b5636d8db0955f03bc9aa879518bd2a4e31e931095230d0c4fd4a618c762a8450b846924d9110e11b86db088528ce01e91828d7b1af435884b4945711849fb4a278c7614942cd84692abe2a8250fcc451986547c57c4a19a3be0b2a50acf290a76401a508c3f30bbe4362503c68f0dc527f6023917e93cf279c54049f989d2162a1a1c1c7299903561a180d5004d27de5198a3502b229824fac4b509621a3422949f380de43c24f8d1c50b4927b623580d0908318f442049b7936e2cb2119c51304651b2e47b86ca93d706440c4802693c703fc4f149e98bbe3c524f3ca950ed2298a4f2c5b31501278e183838c86870d0c01349dda5d24e7429585a48667001c19949dba63e224469e904693af06344f289cd016d274e4f7852d1fae556a4ccc5df0a5a26621a1c9cd0685273e1528220939714ac3b0422187e242ba068c0d1044127262d98cc2938f32b46458431198126fe15282c686d721ac1b549b78ed22c5a4d8ca950fd62a3a4d6cb410fd62cfa4d4ca97134b1f9c54a499d9686265e3f38b40930b29e42838a8e92d327341e948cb91962a643f58a9291971f9c3f48a90839b265c5448977041e4c1c30d83e911964c9c57489910146102420e838f0c8e25cc2e191911e52173c4b480c3039a32440428d3a92d325dc10793070c36232c4c883e9264e028c32385c312e63ca42e78a8923223abc00a9221010a38aa465c8cb1c3e191c10793070c3625cc1f48409083a17745ae8977232225a45448ae9193e1424061898513460cf44ce91830c56003c32681f9216e239a4c2c509130a19343158cd093470e7ca5d48cb841e4c1c30d86472322170c4b98a891196404a4cbc647132d26766508b71018632e4630815b0b6602140e883952845265e4bb820c931f4cc461a498591c620744cf8c34802f005c005816e9303349407b94bc92fb1abc14d4979854a357a4bbd2e7041d24f666687e919a1232e49e88cb198925ce8968cc692df52ac8df496b802e11b23f7d3850ce9088606e8026843f087c11087ee92d3180c2ff8ad492cf1034976496387b20752367c6cf22fd258661a8769196d1fbe3f787f4882b) (ReplayFast.packedGroup 6 0xc3c1c64625880a03fc1f2886d207a27b41e382a916ce35cc395427f871e01042768f33005201541b783a109ba107c0148055008213b4799836f09ba13cc31d80f10c8e24145068c990e9a1b1436d886b142e14ac2fc955b0c4a169c0fe81e10596086c47e850916d226744bd8085107a216c13f48fd933a18b45f5864d11c242746d7877917c5137602080ff09e621b478984b30b7a488c119801b14490dbe31d83e50c8e102c89a93d30fbe223c786841d07424e542de891080ab010401480ff1e6613b41f286471236015420e94bb078a1014a4f84dc80ab0104279802901fe246c2b8836f0e261d3402a91b716b90156159874d16ce1ba402a8677154a1a3434783631bf6006c7d88b611316021c01b88fd15910dbe02084f3005203fc48d8f330c76191c8e8899310d60f945b3932b0f420dbc154872a92370f94205913527a6223c20e83a114d24e5411b801b1ed900a679980410c8e00a450d809516c64f6c03383e5264e13b4279863b23a22c643e5841d2976246c1e083c50812168ca4f85a50f5626625b1c3e5081610743e5c06707ca1f2c519c1fd1465286e020802900ce026c01e822d059524ce33487e715f230340dd89328cd32bdc621866919cd24ce3d787e7188a31bc57c933105fa0f6c1fc8832805301041f2932704ca3ccc276864700521074a5d829b120a0f041e2840b0812168ca4f8c7d09ba1b841198d4a89bb241427989930b9214acaad402980820f94993826509e600a40df86af051e1b7c4478aaf0dc21caa0dfc4b50966137414c402980820f9499382691e6613b4279863b0566191c50d828f00521b7450b886b059614ac1b185f9120a494caad8dfb0b923ec42998e29010e06fc79c819d1f0500a650d828f0d5e0e7c02083e5264e099413484f30c760acc2b88a690dc63ec433b903d154a1a2c20587df01720d8c16487c9120a1e341e39309005226b45af89331fc900a602a89ef0052450c421914715922d7e0438a769593393c22f8e1c94ef32143f58c8a943701041f2932704ca0a64117888f0e9a191c8e889929223161c488862503fa3f224ebcb5326622aa24c9c4f30c762c64482932a904f21ac1f2938d083908fe2058a7684471f9c65641498b66325a020c3e50ae2191c31d8149297608fc68e825f0742010435794070dd211bc2308a1b09ee2d8c3ac84c1002a009c02480290c8e0f94a5d83a1062a3ccc15984191c1a088c3bbc01b010a09be7138e251c5e385c2ac8e0e84472da42848fb10446210c8a38fdd22e6402a0c5c7e91111010611f864707ca0524a5d838f0c76062c03e80a122ce1ddc1068b8508324d7c0fc93e30b4e16f42c989d702ea4d540208ac9083e209c2848b6904de458c091899284df3b9477e826f1de1209e7d88313036e209c40e8f14959308cc5128fb106273f741379014831708fc3238149041a062c3a6864707ca52ec6ef8f33002a3a9c10693e30832383418984611b4a12cc2de8d328627191c534801b1eda2d7c3be8c20847f191c1f28149297618ec79982b304d208fc1898e1f15921b8414782932306083420c80491bf607e47d88bd1125a4c1c5a490130b9214cc8029569037d2f46274859120262d245f89512969316dc13a4ac98e9a0c4a557c2a90591223e205888e862708fc0a4864707ca268c99394bb0c76083420c81f906260a3c357817505920aa439587df0f1a36d43e48f668eef005431d82a3007a1304685809a86271d6400a83e513464c9ca5d8f3310d61ddc1068419130247444b48313008e4f94a35829893032abc4778e3c8eef00f4739455581863b021fbc3e5051a025416383c113ae083211fc1490c8e0f94a5d8ddf051a0b2a0a4c63b1e660f9432381fd0292387c9738713047e2b2450d80b901ba2d8c4ce8b2703b22f5c23086db238a2a842aa825f07ee1424325897b107620a45a48bd105860c2c9d7841906961ddc4ee817516d202140db8981072a2f625a4c63b07ca08ec164838f07420f1c1a6877721ba114c2d28175036e049477a8ef11dee3b942ac8efe87ef26741fb8b488aab1e642aa4b498c76097c5a443f7933a0f945e882c306164ebc1fb84190696352c3bb8175134e2ac25a4c3e504760b2400d83a1078e0d343bb90dd134e16945f5817516920fec5584bd78c761ba4347868b04763e941d08ea71daa11ac03d837326552d8e0509457095a01a4a7b4a1b954a377c16586e91d0a367c256940893db12cc25a85bd28fd25ee3168a1a847f052438992e71c3e07f431d8f330e0a0f94993823f01ba267456486e10dba113c550886b0a5637ec4bd822b051e10740f081d907ee17e42748b2713da191c995859b02ea169c5584b278c0217fc656497b87ca4c9c6fd852b10d607f44ce80b90c761c1411d838f073e07840ec85f909d214ac4bd89ed8f1a1d542b789ec92f718b4323932b0b3605d42d3897b17ea2d8c32691272a852b263a68148847f05243a68ddf0596449411f4a1b9a4a1de45ec49ed8c5a32644d38beb0c9a23845eb892b08061f5a4d3c9c90fce16cc660414983fa3ccc1f28b27207a05248a586af264e1cac3de84bf25ce527c407c80f1359052697381488aab3b542d241498292155405c81fd17b51556593903d07ca0b2c16683c105521074395855508d22b223c1cfc31359052659391d1207a07f431d8f3307ca)) (q (ReplayFast.packedGroup 6 0x7f40688b3d136103462e480a301a1046604d80692655038e23085ed01c5040688582c881c7118431d93ed1d62471464840d193ee3d2a048c0291f4600a415283e50c8e0244068937f041903460148d59012200a46b68407054a0f9432390df01a2046c10694e301c626fc0038c9d13f503461cf83e5054a437c861840721d228047ae86bb050221cc5578674813b4754126409187ca00a42038d6d0122046404e81010236044c7998647027a3db40428ced07ca0a9420383d301a20b3209ec20d1ada101c15287b70c464c5c4dd80d112f104061528c611aa5037620382a5104d034610680dd01a20fb418683a0813b00a4048811b1ada0f94323820d139e02741468287137e198c0f08a910466360204ec0291e66438c04883e5264e35b41cf84070236191c10689cf013a0a944fd887318be03c431d8233164e26b4316813d08c20404331949d234a16942d381750c9a20dc0f5413d8052438c1198f3301220f949938d6d073e046c323820d139e04f404ec3e5054a101c62f811b0f6e188c04e89ba827b046c20382a507ca191c5af8b4919ea396c1e985c9293e18742758f2e820311841328a2101cf1b7c0df409d9fae3cba048c029140235b487486bb012248b46ac90e30c76191c10680e708c24b9c11990cf013a2c9c4d6831301720214316864d11ce206c09840e794d24b9c375809d190e356c073409187ca00a45008d6d00670a0499b4029805210fc08080330e9a1b6c53080910a5612b45b38d2081c31c2c11f40918052191c7768091005246440198e1f0506021432383e5281652ec080874d0db629842958461087e443c3a48b67061e556c9f184a704fe09bc00d4033887e00cc01480910202019ca56945708821382019c029232202447b68fa9020211bc21f85710c8e1f6423080ff1e2616f40428f7d1c52517470b8e270a26091c8b98899113a435c4118033041a538c635899118f900ce714846f03ce10240f88dfd030604f40aa8a131bce0384220804b1baa38940198e0e8203024421f80a1005246440808e1f0e921c4c3a6828301fe1ba4347801b0a1e09d2080c02901220284080443f8052351c04880a1012200a421f91910c8e18ec25c8e1f0e921c4c14191a10e9a1ba46bd91fd0d1e526c00d85c90c96160e77d81251c5510fe0148101a32212e431d864716be33b4675910d0b92544c71540d584c24b444c6409181aa0f9499380290c8e040404893d7141a08341f294e301c631f4117c39f2afa42d2048c4610fb218ec1f29327232210240fe89a3120a28340518785045e223c21f85a5163202443fd89ee887f071423087d90a5a2ffc4f786af012a1104259422f887e08bc36f869682030354014864702021d242c18eec82030354014863b07ca4c9c32385a327ae50e4503839f28724e6c006863b1a0e0834a7180e318fa040400393468b4700a48c88b5f01aa0f949938647038a07f408b89a30b064bf4643850f10d62d2425c863b07ca191c88685c9236a24cc14f90df0136396a2c1c86b097218ec683910d0b920f94993890509e6556c2ef89d281ab03543238eed00510356014863b081207e40c3818d0ff6035226ec3e516ba0b3416583c11b2210721b7ccaf19ce3efc57c4369967e1fa45a1411186d2303202ac1f309f100a601487490222191c02a820d00524bf4512823325ce1e0a088c64700aa08341f2811106770e7cabe85a2822300a40888edb06750da63f38c0a867704441f293270c8e01541068f3300524bf419d93d70c76283440787b70c464c5c508918d11510cee088802927d90c4e2d392c7134d0446088802925fa37ec3238055041a4b9c4d68b27190e16dc5f58fa885070a0c5c1418b8fce19a202ac055022300a43a44101858e2734039807126560a643588aa50dc5039e67087e719c5015601492fd046607f420480e706763f3c08b81010fda028451280551f6228ac2568312820307f4073840900524bf419d8fcf02220a8c08b83e5083a191c4d1828d058e0f1c0808095141a27bc051930882030f9414682c7079e0a7c149864713464c9c134802925fa08cc79982b3013604047d880430a66062c7e8852509d63f5c5f885fb12650cee3238ca126b617bc2f084c10b0608cc27c859120263b7419d424f8f321e841b44219988a533c57c40e780524bf4119840903fa039c0f882191936289210cc02925fa08cc1f28409083a18fc79982b30c8e268c10c8101049e062c147910b06de1374a4b89db190e1f3c91a8e291eea067479344dd846613ac5f88b5f1c51086699392fd08c2511c5068a2b2122525caa385ef2a5e169c4549187231a06fc3e786df04324f14499424fa5fa08cc7d882690202062c127436fa7ee396c2758bf116bd093e29285331c52404c6c08b5f17e2186c25f84eb0f9e22a4514855b0d623f420c5c5a716924fdc2758bf0820308cc323818b0b92272480940e7846618fc9ad81f91bbe42e412784f90982040407385910092404c2b5833b8316272213fc235065a0cec98489ee831708cc0c540558c76103c6bd93b880831b7433a4029808200a402a80670a321fb4165405580523ccc02084ed09e618ec1f2864700aa0dbc31284dd04fe1074a5d8905077e0f041e284091776527c973874d04760b345ce836313b91896279862510b71d34187c40501fe1b6c50b8b670f32) (q (ReplayFast.packedGroup 6 0x142478b8bb526de54fc41880f110364c1c4a38eb118f10636204802905c614243f387d115ee2f2c150936f07ba54fc41880f1103621847e7935f128e49c409882b7031a09d4141807d043621b49f643ed823e3ba21abcb4113422f2a171c0c501862ad211fc8fd105502d6200862b0fa21ec4323823f135200cc52a8a3b0f6e0fa4150936f07ba06ec40e909b0766238c17d82e3148a0714204863f07a604644f2864d2a42118419d84f909ee1c3405a433b864a42449c741198c362fc408c80b485c7079c106423f880218ac3d8820107da265c54f83e903762cf4a468b2d02b613742808b2308c20cec58482a126de0f74415909b076624ac432823f132243645908eb1292e03c438282e306ae1f5a11fcb0905422cb41f48a9f162e028c11f8b21264e25a457e433b88c22cb40ad863b260e2d7420f85df0e9a2c5c9ed868b26622bf43c3882f072e1d54414833a87db0804200862b0cd20fa447d921515c216cc457850115a2214423088bf126625e486c94970e261c341f64979956a2b841f48ac301460574ac28acd264e2aa44b4d48b12b70874787493395c24c1c5ae841f1d621d8c56180a302ba150c26684cf026a3a0247dc62b0c8e2cf447d88af0a022444499936f1056427418994110b9231e4625815b129326440518f2892670fa45da8ba502b60c4c41588bf03a2133c2a1891b8ec61f22488d30716ba1d8c3a4874d0e261c3434589d50f0e1d5447e882b117e4914615815b03a2133c2a148fda13a0c4ca8785c902ea27a247dc62b0b66544c189882b26624dbc615841f108d22be31586470c9a23841898c208cd318ac3f387d115ee22bc4d38cc10cd2056c28082750626209441588bf26de49140e88bcb188602e426789910a8631b43b1817b036a0e3c1ca8c33050522be3f38af70c7618ac3e8852511f619a4280827508c216f45068313115e166a47dc5250c7618ac3f387d10b4e2d2469091a508c20c4c457c1750f1a20aca879245107e310c49889910fae1c1498d94970e96511484890f10daa1c2446d93288cd319a4558899102f631b226eca6f04be3c5c58b8b0901720b2c892823509b922ae3b19576911f32bc89a8c5090e70804594486d8dc23092433c0f11d61216e70f8af890a32b441898a9e908f16cc5da484181c20f94a3d8317074120de37d8c0a804740640118ef880f704ec03d89d090472adc9b78b86903314042838c88901f28e49b78a528a472c1c9b78a9c8013148c00447fb8ff6030c0628aaa8ff7211c51840e7a60e3ac423087a10c7a44c489a82650cde04dc12380e707411f2e2d98bf715c22ed42e58cbe846708cc4c247298b7a1ca21bcc00706f10d463c683508cc717bc33147a1911e4bda1a0c3d910cd0cce1a08332825f1efc09745cd880a17323c1c7bb1b3114361fe850c8053047c014437786ee531a3b8c72d1291073601981cc8aff127c2bf475d893e386a28cc0670a311cae15291388e1749043ae4707850e3672335c40d0cd51bc608f8f328d2f19f44ad46638bc223ea312c5af23cd168e1ca87068a1b05fc6b3410f8826043a26bc3dd1a45119e2388850887f31dc2868ca881c74fb407186b7132902d605a82b087ef05d450643f58a8a0fb61f789d50f910c4e2018312875f0564aa8433d8c7627c219dc8af03690c4e230863b213a24ac0f781ed01e205d49f691c50e0a50842d2430f9d624362146cc6b16e232fa13fc4610bda2102137d3951a59097e2ff80c70ee1091e1f78ffc847f0f740dd82fd07e903762ff8819103622ac47384d70baa1932048d0e121ee1c4c27c405580860a62019c05507ca0a94048823f152600cc9938991291e26a2019c055047e191c68383e5080e107438d8663006603741d0423f80aa0244871813c83e70a946e341bf831e1e7c1d74155a67255d204ac63b21c20254aad405580aa055459e80911c3e26a20aac1bf0122191c110809103e6279402a89910c8e034468381bf07ca10240fe8155083a26a43db919116ba4e540f583310eea460c1658aa32836012452595270b921b5423384b2845b1acc2cd41f3837e024432381f30443083497389a883e70244323805503fa028c4f289f703e607e62e48f2883e70f94204841d03fa4f6c1d08d1d10b61d220aad30302a906fe70f80548307097c31d8d7b24de0dc42d2405583060f94323805525ce52ea02ac18300aa024420c81bf027907ae19e87c8837f18ec89a90fd07424e5444741878086114a0aad35f28663bba02ac09100aa04f654787e9152d015632383e5027a52ec02a8091041a26c4205863b21fa1c743ef8d2d07ca4c9c8c887cb0f921a2c4c04095a1c2548a02ac3e50c8e04f4a5d8419027a191c10683e51a0e015406894bb02aa1184993809111961edc27c863b03f2061c0c683e523a225a4a59822d012a4f94ac6872a82ab351c31d83e5264e1ee420587df21fa1c7411f820d0dbe4e4c4c082a705460fda08cc7bd29d501560488055232226c2068c3e50676268a02ac6471a0e01541f2863b01a21074a5d83c10816088404d846b023224b48e281be81a3191c02a80d102a906fe27c86b7192103461f28a3280ab191c1f293271a0e034420e840b03e618ec02a892d238a40f48e88c910de227144be4183812226c2068c64701a20556106813d81224b9c4d840d18c8e02445349545073e) (ReplayFast.packedGroup 6 0x2f40198bcd133a0a8413f81fd15f109fe1ee833d0e02339a05ec029006200cc4d489a1179900c60148031017a09fc3ba888f07f221cc59e817b02922ac4073843e84ff00a465780bd80624c1c311828d017a080454f40bd851a09fc018841f0c8e0aa42e5842304de02f2211c30f01790aa61008b3e851b09fc01893070c4644d459e841f07fe0a3415485010a0e039c56742a9959a2dc4570428d84fe0ffc3169135083e00c4323828d0a02141c154826f0b6e108c0738ba28b6f039c62442a9a60e44d41878bc526de20ac84e81ef01e21de47588c48851b4c1c3118b3d0b6e09bc1ff9135051a172c3e5866d173d09be31e840b0fbe4c1c2f2826f0552209a2dbd3070c4644d459e8647061e0ffc316828d0b961f2c5378b96861f18f420587df0f2a4c1c2ef9131226a2cf41f4841d2aee0e843c386930d161a441658139184a55cc52b88a684ff00a413f8201168509fe20f8031005216dc40c83e904fe31144c8862d0ff109fe1ff862d248a20ac84e81ef03da1de4078817518de0c3c537827f2aa520662db83ff07d220643be8991139231bc0bd8ab10a0e338a40cc3ff0c5a28446229245105642740f781ed01e205d41878a6f0b4e3484aa9430f861e206220fc031083e1dd631e913101c2516cabb441f840200a45a180290b6e18b40188029083e1dd44c887f998de108c5e647758c5a1dd43fc8b9b0846305a3fcc62d248a20ac84e877b8ef231ba3bacc4507d24c9c922883110c20f645c18bcd043a0a8406382b6883f00c41f48029167a4c1c5ae841f0d7b4e54334c775142e1d2220fc1cb0c5a107c63787791072207450f44f7985e056c686441f91d60ffc9938c450c5a4914415909d0e9a07bc43391b6806300c420f84dd995a1fac654441f806200a470f8cae867b4dbc06394b686770f7c38087af26de031c4158831125221fc43092a882a705d4aa840318062054c14ac201135909265e587eb1789054e0148031024218f420587df0f1a44d40a9824907c618b4636877902f620ec20e8879071e0e7c1b082451ed909261f1862d0fd631ac3bc817b1076107443c838f073e0d841228b7a82a718b40a981c19886108463641538c5a1fac6358421187d048667187eb19cd00c6018807b9c3e01ea05ec201161101ee100899c806300a4018807b040e387c04ac62d18de108c57c407b87fe18b489a8991040e311457c812126de269c4158a6f213a14040f781ed04ea03c40ba846127da0cf43cc8a170db61d32018c02900f60cec04a8031040e02f431e94b4817b18b457c8c6f0ef220e440e8ce726ca330a018c207006102561f1862d173e2f343bc817b0c7a102c3ef947b10761e341c7839f10f20d841228b468063216c70f83ff18de05ec20f8275088616f43168779213a238441d88791072207429283e319ce0f84aa8935102a200c40a980bd038219340d68a27012a1e341b08245050608ac1cf8097052907063d78a23088616f448f85250a6618b40de81e70ae2134426487c51106283451387630ea61e342b681c11d621fe479a824906960e3c1b0433b80f60cec62284dd134e13dc2dbc20715f113de31681592b0a31ba26ec20702410cee316863d08161f7c11f878d173e10845cb412195f20484622423f8c7a2104898407b87fe18b489a8991040e2be46228121248a05644d380a3105620bc5378da1213a20a428081ef03da09d4078817508c20cf45e6840507ca10741c781b900fa0dcc03d412187fe18b4922882b213a07b40ba8a0d2aa609d42808a6e80531fa40148121195108be1ee8d3a824308bc11f80330052100431587b114f22eb4150833b18a2048459481fd15b20f741f682fd260e55dc61185e10c361dd43bd8c97142e2344a238dfa824331441508401037a4eb407b8839107a04844348c23233237143be870516d2325c2d98edb1bf62faa19dcbad05420fa43db84010f62101426e8b29038a18fc0fe935f15b203c41ee83ed12320bec28783d318ee118419d44dd975a4eb441c881d26424b9c56c43ed837620cc990423f80521fa4654822f040200a4315864716520fb43258b3d047e2eb464b82011652081c56c84e502b620ac84e8313282217244a48c50847f325c1f4862b25ce4c1c5ae8ad90e9a056c345823f18a250440bd883910762074414958503a206d461180b9072a44945b4423f8bca18ac323840513221074611824f047e4cc21f6c029045e08045948b3d192e16cc457422f8fce32b4014c029045e0d5c1f483ed03fa1fa43e8813d0466485444443ed805208bc01987e90fa204f45e289a1167d0d5e3f487e719c108be1ab802908021fa43f387d119c20fa41009327167e31aca08817b1072207420f8c85012e137465f83ed26de49140e88bc5187e02e411744dd8a4a186c2de91a50f9e1af49ec441f8a022e221abc029080218ac3f487e719c22dec1ab8c8504022cfc1f6862b062620944159245187e1df44c88cbf18d616cc0ad817b072a06d21abc35707db081c57943578a0216dc5378c3f0efa08044c8828d167d0b062db82c1128d06362d98a6e816b0e5424c4029805207f4014857125ce02d2096c5091342211c5f540b58fce02d41ab82071349048620087b1270d02d610381cc805302d401482e3023e03ac284862b07da063459e841f15c216cc32688e7103604c4090812c883f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc26e8509135206042118c0c830317fc3f388cf0b5e1374280827507c205f43d781bd07fe346c9ac9551188a20e40ad8991103a247c66187a703aa110c26884c90f8a220c3b1851f1b7e0602420c77d160520ce54e866d16550ac63d1832505623c745f2482780fa0e7c96e482387ca0614388c3990ac90fae1f281850732471a178ca3526de294211ec3e3032e21341838399264e08f211acb5d260e15144ea85dd0e2244c20c2c22b0f720fac87a82a708220c1c0e293e5046e08d43ce81852712278c5f2425b87ca0a94178836504b6363a336c1bb0a424ac40e8815b0cd9206654f9245162d205e4c78ae890031aec91647fb95f2491462247cb8efa1e8656685b718ad1e5e0bf80308ef70f944d18b828e8b2be406181308cdb14fc1d48d168ccb057431245b7918220742d785ff0a42056c0e8932d0997132c29f45418b5e4f7226acc4709aa303a1fbcb43268a2c843c88f9a806302141ca81b6805300a401883f721c632ba1fbc5b700620b1e3f48ca885832b649228c2280630b1c284803104020b044c24357840214244d442c7805200c40fe90e3040200cc16085ff027a048459e82c715f2272421f8cc2858f18ac3f482c701cd0b06014871b0062529c9b1841321da0ee420e91210e890aee2ff854114a903763489576806300c4014864701ba0aec549945113590aee06e80310c8e51444ce40dd8052438c06e427f873e51f2110c647178e09fa06ec0dd006204849738ee883832f343f48bc482430d5c09040dd8062191ca288029044214243168031006617fc2e98ee907ce51f415d81c118de1de40bd83fb107a2ac440d8b492592037414141c18a1218b42ff87e7080631b43bc817b107a2ac440d85a71692269c964852505060e7c33281c085770314284862d0bfe318c1cc82832592205c40d82c1213a239c13a864d07ee339c622870105750fde4d383f72a1d174e5e687e7179508860188647044107ce00381f28ba34dbc5e24031840e00c210ccafd043a2c220c6c10d29e900c601480311f4606348718b42831b1f441b44031805200c47d180e721c62be206ec6e1250d00c62e980291f4600c406e818d0c5a00a410c90e30ff10b1e5e2825f197d08661f4913513224c9c6718c45179a17445c1418d8052037431685ff043206343bd82c70ef209bc3be909d19c6272447085070c9906363169331105642743bc8c6b167a141c0c68c56858f17fc61f8c15167a141c0bd83fb1faa30aa10cc2a5080e0fa420e838f226a26440088107026a10b416389bb04360bec10c40dd880e0fa420e838f0bfe1fa43d08c6b0f2e26443368b7b187e1e545e283d902b220bc10e887101b91e86a08817b107220ec40e8829248a30fc3be8cbf0b6654ca336c991002230fc0788b55266100c601890e302410aa61f487f9179a19b44c8932707ba20bc6228b8310e20aa23cad24526de2e5a147c3e928fa101c1528b5d136a504c492828f0e991dee637826f18291a4e922936f15fd19b64c8866c8d13004409a8d848cdb49149b78b9a8c4705ec1fd83ae8bab0ee498945d38052438c2db87bf0fce04822dbcfa300511376316864d14de2384622909d13221dea26ac39929a5108e20382a526250c3e1fc8245297d039e3f48af280631fa4670402980522fcc01485ff09ba4c1c59e86230b6e00c401987cb0ff6039c55d842317ed039e283850914b500c601480310b6e13749838623167a44d4323830f01ce1f2c26a8201162113562ff862d09aa1932073c5b709ba00c401485010a0e039c5f3430f84de0c3a2dbce1f0061137601880291c3e3ea226ac8e111c6427440e8779104500c60148bf30bfe00a420f8111006200cc6068a5d171a18ac26a92e715750aee06292c910020aea26ac50907d24dbc12f8831105e2fdc40d88710efa186c9648bd50f9e2d343b1932706822f8220fcc090fd23032018c0290402081c08883e9181a2aec5888031171a4dbc1ee882b105e4274438941117c210149938991083a2d345ea838f055308740ac80dd92360caa018c4030c56191c59e8bf70b6624445588a6f02f62f544c88be0805300a42fd9307006102f62ff860315b100c65938029805200c401980bd01ba29e409693070c462eb44478ad9264220bc43887a12aee091c3b18341184504b670f84dc81bb00c401980bd226a0aa420f8b3d260e188c07585b71c3e1354096840b0f960314284863d0fbe2bcc54f86ff01ba4d3c0788be50b263b4a26ac0c50542172c9b783dd10622184abb82b70ec64dbc40e88e3105e21c441888ad1036031428487cb2592251c32684230baa315426a83410d1116de9838623167a00cc2a0c847176a2ad421fc5090186108e0ad8f1703a2174c41788c30845107e01880bd055244d4019841f1342387c4d688ef087e07f401980c50a1203ac76786ff255d10fe06282a10a12172c9b783dd09ae20c4380881b10c24b2409882b70f422df403e8b5f04361b7c14c441f9c3e0922154c2a9260e188c20f8e1f1476172c54744239156150220fc03314a90aa670f89b0817b00a4657802900620aa420f89a1017a07f45a140bd805200c405e841f15f20aa401981cb01d64c1c30d8509139254fc07880c50c8e3ac42e48eae883f00a40188a96855300cc5e640bd805202f4657428d8e02339213fcbcf0ee22f2205ec0290062) (ReplayFast.packedGroup 6 0xe3c2ff862d030216bc0be86bd0a0e193455888e111c60e8c1ff83fb213a207493480f1002208f43be8acd2b12315a11ecacd14de3052008c399002208f235ec6470cde06040be85af071e1964344877d0732170c0cb8f768cb3102c32090e3167a1f7c55d865915bd1a26344882b105e427441493590a820ffc0ac90e317a51a260be85af081617fc922864121c62cf43ef8bd3185219663c683ff28d90046008820c830317fc0c085070cb119ce44286048cb318b4574865918ba18141fd817b10722ac440e912d0efa263a32ccae90cde0e6461a8a6f167a44b20c0c66f24ea2b9c316838f0c8e438c59e8bfb0b8632d41ff815b1a1a05ec62e839913fe231c05180dd103a238c0c0425b812a107c12d80290cb220d2332c5ff0c9a238c40e8a6f26de2e5232cc249135a150c28390e31f520ffc9ac8839103a4dbc579454382fa16bc2ff8543156115163bc935907fe2f7a12dc3e5005220d420587b90bfe26b40be825b0a0e10741c78545107220ec43c85b7073e26447b68c6b0c82438c3ef8c090f1a12622dbc81d15e6491461f4545a6b2150e1ff8501a1c63ea212dc9ad02fa16bc31485ff0c8e2ac432683a307fe0fec47088e31f52427440e8d6d24d20834078825b219e4f1c566441f812a107c9738120883f00a404a812109ba2cd420f893d0a86141c67183690a0e14022a1c5ff0a861934471881d15f24dbc0e045438bfe0da428fc17d08062ac220fc09506d200a404a812109ba107c01481210a0e24f42808ce287ab05641ea4501884e20e420185ff15e616dca7784f7997e1df461f44dd8b5e24f220fcb35127a0da42ff817d0c9a2ac447088e307460ffc20183fb213a207493480f118de2be420f934b002204f2221c3e10e020a8419e43f787ca51ea04ace1f01290aa61f493110bba43620cdc545260e2d740cd945b0f3908f65ea92451575084e0bf879106b9042e103897681af230c0dd810a812b035c109802925ce0252109c2130052035c11e8cd1040218a42d785ff179a2be454b936f0a1255e211ec2130052035c04a823d0b5e00a404a8647040203ac154877d0b860aec10c8eae855300a404a83e90b5e18ac15485af0c5617fc55a8a3b1586142432688e111c6239c43a881d103614349648acd264e275a154c0eb005202542ff86470f2a424c40e88e30c9a14245318b3d02b2170c0518e7e847b18ac5dc8ae907d208041ee936f151220c4417850911a2206c43892c9196e2dbc30d877d264e1f3c61a8c5d0ec60d02109c02901ae02542218213012a2cd457c85ff07d22d0c3fc82a9080a4392109c029042508660628d76842716bc04a864704261df44c885c3047a4d143d383f71f36109c3c887a11071084e1f48213153e2b0c213883b105221e42868acd080a10741c7854102ba2cf4570421387d217fc3ca882b105e427443a8871084e2c2458b83dd02b214345908405264e107410c838f0425110e66883e917722ccc574936f105620bc84e8871282231749938b6f080a0f741f48991083a30d41c7821d02b2084e455832a812b174c0c585af012a18a40fe821286af2bdc3f38af8842717fc1ab821315f10d5e2ff87e715ee084e9b7881d11c60d5c32640958ba6062c59a809507ce26740be85af0bfe084c10389a90a1203143268ab111ce0fec40d8c6f24e24c9c141421382fa16bc2ff8403088502564ce821309ba264404a44dd8fce109c32c8af6842716bc2ff821315f20254622924502b2101468d8a6f105e0444284882913521504989838f09ab0ee420e42138fce100c57b94ef1885062e46784de81af035c109818b040210241f992e70c8e52ec01493070c36170c8968b5d0ec617fc26a899101a2504c0f582a505960354a0d952716da292c21f8aa889ab13542848a3b150219cc53144d58c5217fc326842315c21994561442391c6230440e88e1248a19b46154213840207320c5c5ff0052080410789a903fa18a42d785090c9a238c40e836f0b5e18a44d4864d11ca20a432387e7031626440688c6d0f2e0a0a0c0c5ff1ea63cec266864c81af06040148423260e186c01486470b8644b426a8b4325ce4c1c30d8b5d00522cd42ff864702fa13740cb8f99041a0a3c109909d11c2193426884cd0e9a3a3c7c2868b01ae114a26ec17d260e186c97383f3041a1a242028991083a0e3c26e8ae5157a2b1c1ff815d1a1913760be84dd07460ffcac48bf889bb05f4a7784f689ab2d743b193070c364b9c26a8b2d153e14845a786bd162d13565ae8763260e186c9738427107220fc49887490e0a23b426a89910f9513562138839118217fc26a8ae127c22b0a26ac4271072100c2ff94ef0b6e30aa211d3070c362d7459a92e70c8e170c896876315d232dc0ad87490e1a1c4c4ea8817186a028c4178a6f1ea6230c2668542830300a40c042f787262532109c7792a5a4d620c0cb350bfe26740c084df0b5e084c57b82f70302084c57b899d09ba137a109c99d0302137c0be85af166a17fc26a85091352108c4ce84df02fa044468d8c431322065c3d38ce7042631b226acab114de0ffc20183fb09aa31c20c0c99d166a17fc46787e70b5e060442d850105ef101c15282070e360bdc4d480f10a1250043264501966a267446787e70302216c26ec17d0b5e17fc08883ff08872ac428482071351060646787e70b5e)) (q (ReplayFast.packedGroup 6 0x17ec2f285df16ba08041f791a502ea169c12381b515360c4c41243ef83061d34127c38d0d16093a0cdccdd042e066c18c41d382b20f640dd94cf03a6086c41594f305910aa69e88972842f0aa41f7816d042e2efa109c62f0425085e154877d0402264410383f51672085c63243f58552150c28383f519b9141e1548207132208043be8b3915da15148f78506842f085c5764625876e358a19ec3dd06790aa61548bbe842f085c2a242a98cca150c3128b3d040e4d0c10082a919ba2bb42a2882b213a504459c42a9840e028c10094e5268619bc154838f0eea2bb4597819707ba151432c909b05fa300c9fc82a107f2347c1d946658c4a319232ccc27186253c467b462587d24c9ca458bbf1872081c32c8b3d0146189232cc3e9264e2dd2312d3f912b517fe1cc83072a6e1b944a286b10e0516de6038c69048a2de22a1c2010a85159630483070aca0d240a887631041150e5df8b390b6e0c642a1820718ca504441c881d0efa32ec2728aec8a87150c66e45b793220c622a2c4e526de324a2a1c31907de28243e445238b6231fa28fc5f90b2a4682284c6331995141e6329379198d13fe8fa838c89ef4e9c6d643f5914a0fd224cd2bf09310a9e1f087692a3e42fc6004105854e041226ec1971ed510fe6de84fa884747bc930441f85420cea1eac6110ad90eb63b48b4e862718cc189435da2461d32160c0c7292a4dba15dc5bf27e908ce27f89248303415483d848d1cb9052604a8ad900520254002812d0576035c160814926aa03bc35b87a90eaa55da0a4cb3d0302327c0a48c230c5208cc53742c78b5e05f412342c19dd20aee014812d040202543238ad90c06327c2d78b2902fa0aec0cb82c118461df42e185af165205f47bb42c184e6314215dc029012a327c002812d04022ca42d78ad90c060aec4c88c22857705f43d0824685730e5c123412d812a04b400242738726091e1ea9244844f1a1c113423d82fe05f458d41818f720fbc87a80ef26aa1bcc123879c827b04f455f815d15a504f60ac815b1839035e70f8005812a001465740bd8a261892002c005012a0b1a002c00525ce025409e4005817a035c0c080048447097c4154181812a06046574219810a08ba0c0c0290c8e025409e877d0b862b642d78c9702b626443d38c5102fe1e447cd8f57001e1f82002c0d7000a025409e8ad904020fa465785af0582308c53c882b105e056443a88291c2214345b4932718a1001606b80950e5a02f409e8ad9165206043be8caf02fa16bc28f8427107220ec64b881d118220a43fe852102b607445ac84e5036614fc0938004830332bc20194ef184504f61118cae81af00a464f8095802207f406b8507005200440c0813d0402025411e80eb167a191c89685c305760864765425f91920d7206bc0290022060409e8201012a08f40758b3d0c8e49d42e180d7147614245598eca81af191c2e1927504e618a406b850905760f7433240d78c5217fc53f8a53101e031c12f882b105e344c06b42738bfe2a2421f8cb4847b08049aa878d167a0fa42ff8647039a18a42d7823d0a0e193447088e71192206c1398a3b15c236e40ba817f17ca2b340788765264e2aa2139c8e71036238c460881d11c20fa4211866d13462a045b680c324e108f65798201039a16bc59e85ff047a10fc65f423d84022a3a09ec029012a1374008823d0bfe24f40e080e70c524dbc40e88e30c9a1424100813c847b00a404a818109ba00442ff8201039a18a411e85070fd2193447188e7103a206c2ff8647027a1fec3bd80850e8908f626e8201039a18a42ff813d0a12193447088e3103a230407392450cda13da073c0e715f1060600881fd002202542ff8029047a060428387eb057209cc31485af0c9a238c40e824926de2bda15cc7eb0a0e17fc32382010af618a42d7864d11c6239440e88290b5e0f9410085ff0c8e2bdc4d892450e1e310c0a889a310463db43cb8c6c8303004404a8029030209cc31485af0bfe0924579936f103a238c3268509040226c2139c201041d06060088095040206043238029002208042bd85af0c5217fc32688e51052238c40e864700520044100857b0b5e0f9411e80ef26aa1adc20481c5012a17fc2db89b113461e8c55383c7054a1e5c635840f13fe208c0c28399070654dc12dcd7504e508f604a8120802300449738095083e00444d6823d0a12081c4d8423d8052150c08541818a1226c2008c41f012a096c0148011047a060454f85070bfe0ae431485af0c9a2384471881d11821a4c9b7866d10810ae658285cb21c62c2a0c0c5ff153a2c1c5988523253606041ee85af106220bc43088c321c62cf45878b2b0a42056c29f84cd25d508f601480110bfe18b411e85af02fa1514283864d1562238c47283ad07460fec40e885f10de20a41f48659159a2ad437f9327155219bc4c8838f15860ae40da832125dd19662ff936f0f2a4ac435e45458052004411e817d0b5e18b432c86891322151441c881d0ba11a2634487a1871e19ba332c5ff0c9a238c40e866525624dbc35ec77d176908f60148011199a2ee457485cb21c62ff2008c5ff00222ccc31485af167e141c32688e111c62074460823d0efa2a7c3368b2c847b16bc2ff86290c9a238c40e881883032a742d786290bfe193453788e111c62c5440e88c10efa20ca008c6470cde) (q (ReplayFast.packedGroup 6 0xc540088221a1c60482068c3150022046c30f87b70c7e0c540088413038a0344a544109a542207a068c4b90a3d02561f1827e80fb198432e87ac8067350c70340119322004412d807d012a0ffc9ac883b105220f44348839103a05f42d785710c8e065c019812d02121e9c1f583a701a2081c1ab82210b8e3dda110c60304424f2c64a85d281a30ffc32389a901ee00c4141839f01a2174c15082db04860d4a084ce1f08161ee40968571012a0ffc9ac883b0ffa05f42d78629081e186420b864109724bdc391871d0fbe1e349d385811b5a115408485ec882f102c3dc812d0c8e341c32084b925ee1c8c38e84f70fbd103e20583ff1efa1bd4425403380fa00442b88197012a05f42d786470efa00ca04ac095133a387c4d64095a686025459443a78ae205f4323912d0067170c7bb401180660044181c2b11c3e062a110c0db2795004603e822109860042110c033106a4d0c64f40338052103c019820704b608849a189911c3e0d5c1f583030c06181441c881d1d4602e406d956d0ba50c0e4c880292686081c3168357060a0e9c18185d309ca20ac84e877907d731bc3f38c6c874f081c9a1835707fe18b46a387d901e21c140f78839107a207443492b1074e0b7a182ccc10fce330a110c25b07c60ffc110802926860482110c029040e102c9a1913507d63df42d9862d04421fac579894118d5088657b8c6d02b618b40bd90e51a1900ce12d822100524d0c12d83ff0c5a387c019866d135209d407b84de806700a470f9343135200a470f9343006618042fe8cc0806718b4930883d10d200cc07b802907fe174c4d39199060a1c143ec82748443105c019802907fe18b426b88cb24c203dc110883d054221a416f87050fb2321c26fc50f1271135e9fe8028882f00a49a1803307fe18b44d8824925fa498407b82a125e5103e03e840f00524d0c03e8e1f1339103e1ca89ac87d71ee47984395a68600a2182c50f17d50c0e32d81cc85634d0c06b425b80fa096c06b934304bf387c088425b84be00445f940e981d2278203ec07d04b6097c04a8bf284bf4d0c7d4425ba6a601f40029343022101f6100807c8463199ca8e42238fd6310a03ec07d14c607f4111807d0c8e05249a9934318861dc461f422f988a1fa461f422380fa037c0c2cc450fce310a06fd343000901f6100807c817b088c958407d80fa07f405e935302924d0c4d840bd83fa037c03e93530c8a1ee40e28149030a08c441183eb02a208bc3b19343039a338405e8cc0846308c49a981fd029219149a181cd0b5e18a401981c511de03bc9aa87230f1a1ea43c18f7d18da096c0bf825f1049096e6368cc102fe1e5c0ad81b3104e2e02118c1fd02924d0c57b418580fa4d4c06f81fd029219149a181cd00660f8c0e286470ee203bc9aa89a315e62dec391840f07c208c41cc8185104617fc12d89e0846316bc63587a902fe0e543c195891ef908be2a9890a842f08c49d240df80fa4d4c0fe83e30f72071407793550e3a0ac41c78399073e085c0149347268626c4077870504923df47b685b3010a037c1178af6856301f41f184170839037e12482a11efa46d432387af0ee20f7c5798c6b0562135c060815b07f220ac418882f0f821bdc1f6886510c2230c182830323320b7415b854701e603d412580de8563207c9b28bb4842f1adc20b81c5056101f603e83e3000a05b40fe83568427196493641298f22299a03ec201000a4ff409489a5025204843f3862b0c06072c0e283e30c8612e410b85d30a8a0f7415080c1105620c440e807d1192218447184df056e16bc10d864d0a1e09d49c88cc10a42084c63683990ac9085e01981cd0cd226443a48cc118da1c1410b4129a7fa26a4323866f039a15ec09085d300fb207c418881b0182071420483e30d12143c13a8d470fb21184078870d0e260c9403e81288d13207c418881b0182180c48c813101e2021c343cd4704e919be25c86030c5216bc33785d30542207c26b882f103a230c471864d0a1e09d49c88ce70c061f04a418cc28cdf04842d785710c86071432380d10cd2264406a82830b8631bc1228fde8cdb1ca45064669897219649c890ef24da36f43a34665817249e203ed3af00fa2b5450b465b81b654ec4de465989721e0c50b8445888a526a2d1d2e7029115165e5881f15ed150e06d8d5d13790c8e17e83f90645148e1d594ce8a0f03c432d43f589c244742228e9e84df0cd413743ef876e4a1219ac3351752060219ac4850922124c723428f9cba3f0423f8e4e84df55bc72d4247809a113a049c19d1e9d0236049808d004d08fe2918cc6846b050c8b6419b8402066a10bc213119a23b20f5d28d1b563c140d28de6836b13347f5419b8336085c0da82a529a6101ca0941b5833606d40f5821703a64e5411a866916b908d659c8c6516ea300c66a85a319b907ae10b81d30efa4e541f9866f081609bc11a93bb287607ac2e182a91b862dd20e9c22b073e08ea0dac9910337066c10b828f0631066e0cd83191872085c0da93070bf60fcc8588cdd0f62300ca50823f18ca0bf40e9423f840e2bb20dad3070bba0fcc7d38b5d047e102c19a419b8632066c6018c39042e2d7459e83f31f4e4c9c3a6868b0f0e1d548db8925078e4c1c2fd8201040e06d459c8aed1a36331a0dac217167a081c9fc840507e610741c79327260e) (ReplayFast.packedGroup 6 0x481a014c3f11a2a1c6c152840d218e07cc1644005806203bc0148005044500a670f80df0062387c0c28005800a00a406f81208223087415b83b128de55da073c0c10ce1004638d80f1255900167d18029000a00a49a180e700220442073d40b01cd00460a480e707ce05b49a1932703fa00a400885d3133a0fac0de83ff1a4a03dc17e88390fe634649eb817b1a8105b607381fd01ce052431093430052174c141899d07ae0874692883910be1994a5840e7a686052401483150022191c1ab83d9022205b44ce81c526620564418886101ce083c0e6863f0ba60a8406082b7043a0a0c3a4874d0cb21b844d380a303f1039e998882f105205649a180290b5e039c708850f05064f6c13a416d910a34920a4c029000a4d0c01480111351050641788291c2104b684b896281eb01a40ca4029805203be9a185a28053438c01440e78b5e18a45374029805207f470f8221002226c407787051f52039c0b680f5049209cc0e640f587f20bf41ec81bb103e0304150882b10624aac43288610bb21ecc3da919905ba0adc07880f301ea08441258be5043e05d40a040e7805207f470f8221002226c489a820f025a16bc3148a6f0a1e29dc13f8011136216bc110862914de144c18a80a3057100a601492e700223ba2014c40b1c3e00444d889ad0052073409680e70c92143c53b864121c61f7c7d4878d07fe346c425822111a63df2073c011136207342d7812d0c5a29bc11094e302a256140b68c631eda0be44e18fa88053387c4d682490a0200444d88d2501ee0ffc41e8869286a4662008c031002200a40dc8222805300440a48029024200141f482070c3e4c9c07387cf0a8e0f6499881590ec60bf41c994d4805300a41ca8149005208041f49327040e137c27b86730a8900a620582070022103c2a982210c7a05b499887df10561e3443a8c410529004601881c11c3e037c70f8029002208bc0c540299c3e0c0c1588011031600a41038357266220ac432909d07b206ec01880d70222174c15092ab07d610149938201073a0edc4ce862d07fe07b40f78175097218ec078838309f6090c38282dc86071ec43d78ce68563052401881c19c3e06149a18029002230d20a4c1490373081c28f4149837205247b6855302da0bf41c882070442180ca678cef043608ec12441b98562052410383150022387c0c5828306ae00a41cb933102b2150c216882f0ba620a4438821d058e3ec478887630c96028ca6d81b9011209d20a4c31500220e3c18183a10292289489a8b6e8293154c1f48149000a081c8c8861f01ce07043e783d92662056410e8763253d05262a99135040e13dc0a4933102b2464430f882f0a821f1c4388763058d154e0909135081d151e63787e918d515160088c5c8a8300445dc44f780222ba226fc0111665103e00887730022333a181c38f062a0c0c01483a1040e4d0c2a1842d040244d41ab85d305062674301821d26620564a67862d1f6220ac41783ab0c96427441481ef037203c40448686860700441814369826e016a163c3d7043a0e5c195422f805201ee0868a048023081c03d8011081e039c09084070c060fa420e8201071e00c41b482c7045d103e8718010857315c432385c3081e0c543c28f7d02b23d543b48ce08023081c28f801100f6081c1108fa90446180c68d82948447088c61f427382da088430185af04e5097e1db956a80f7081c28f807b040e16bc70f83570c0600c40c2924502b209cc415882f07d642744148201133a05f49348541057203c41c7828328fa0ee489c40d789ee137a03dc011040e05249a1854500f6081c0a4934304be081c0a4934301ae346c70f835680f7081c0a4934300f5151670f81848a3f4d0c0a445099ede1d32139c17f04e50eb629083ac89ef4f6c2a144df90ba196a119c3c704650b061ee82c082330f3408c44d78a1620b225ec7eb225510ee3049482855344b415443358b4e0cd2216c5431a51105ea899414820b18b42844011862a0042066c0cd0209089e31d88a8806f00dc113402180423ec206ec0dd089510569e7902088271da4656440f8b5232fa1d3c6fd19610d4e21d87f485e3444c6bb42198e36511a081d2250d76511206bc6010c062bda068c2f114e500c608180d702060c54008803127fa034410c8a932622155c2f49390843316bc9fe818b16920f8c10c947c81a3269c549912c806300c40684305895604ea018c30502064ff418a8011080e02544c8820727a60a0c1f5803113510346323810301a20c54008809513220634106430582064ff40688315002210544ce403182f61814a6c80308207040c09681030b45088657987eb15ed05b663587eb18d9040e1f18315002205b411040cf820e10b205bc2ab020612f406780b684ff12e49c84219a9b60cfca7041f588fa41ca08ac583202504262ef92d881a30c5400880d103ea4d8410c877d040202540fe85af000a26a4141899106ae04541f585d302121e5a10cc1f501ae0c5400881f526c204549fe820107c60254a3e81fd071e0862035c06b0131096e36c86df0ce907d60fe83150022438c0908149062a00449b183e3038a1edc30f87cf01a215c43be81f512410346068825b04020ac4107425b862a004406893eb005108664d485d306ae0c144d382190505034610080d1005225dc0a440d181a24d0c10740d181a2)))) (q (q (ReplayFast.packedGroup 6 0x11dc71d41119e72067c7c1407f83fa205c40c807f043e4d7c0c780f1057a08740df8a0d02560444040412b87c2047c09587030aae021c9a580c30a0a252a095cab91062206c095824fa58a0ac2095c0870c8e030c282812a843b20640b68819043908ce39187851e59087e0f38797043e191c054807f043e181440b8ab9105e21c41a08393278210243df823303de205c0409353103246f40dc87230ce2149450685bd02ea46943c6835e8467030c55c883110361414043812b27322d4210fc817043e0202113cb9d0e99087e054881902220876051807f0f7e1c8c3c280051e59051608f89051bbd044625c863f038a4d1c32c926d08d21114125407f8222192403f934309f5044603f864702224644326411180fe205c08880c10289044603f8111028b150c9a185408223205c3fd8110825b056c2a94111902e044404088192686151c9f583dd037605640e7882b1062219443084091c3e4d0c40783030cce0a84200887f056e4aac10e86030a1e4d7c0c7839d0a0d04461ee81bb00fe2064654864b0aae05640e7882b106220bc430887126a60cd43d883e902220fe4993861905fa0e4c1fe887f1c620a841da407f902e020403f80a8822f0fcc08f8b3d0aa64f8c2eb93db0e0502a640c816c80ff0af408b807f0c9a130c40b811f01d6030c75693b1102e047c1ec934b105e20a40ac840907d202a407881251f9e05d40d88119871e52ea054c7b70986205c08f80eb018620640e2840907d239ec73a80a3120a149430d8119028a089a03fc817022e0af430680c307b253049af940301e201fc1f49327025a14149a5882b10ca09bc0428515081e144c1f8840105420b7c2308705292e436203fc3d9269620ac43288310c1a030c0ac866d0cce203c181854308020a840eb919904de24641f682c105b61be4353807f098e0c0417f80a9043d045e119864d07ca205c08f881916ba52ec7d381168467205c15e864d07b24d2c417887116ba1d8c1a08604822f4f3420481c526be063c99381170e9a08cc131824e9043066c06f481f83361db240cc149102f080406f480f8f621ebc18147fb8e5a02023fccccf042a33023face6b0e7a3972397c72f0fea411439d90428feb1cbc3fa873520811fd6399872e8fe71fa423d8e668fcf014c94987e68fd73ec47f693f11c391fa614781f5092211e472941f5892a124c0fa428f851e3f0424b848120d51f9e23e85168fc7157411a47b5909a46e2012c7b513b6224401247d988d611942e247cfa06a40ec2678ebc8f97162ca8d47c7847a05ec59247bd8d2236ea3dac9db0f6a12242388e528f6b391c23e904a8f6730fc0ae8ade8f5b1494296816e828305640a08b0c83db18cc2018edf03d91e861ff884a8f3b2f145e687e517951e6e28f821d02d91e5e0c582bd83fa137a0ebc3dd03ae0af23cac50b29a11e0e309896f26d11bfe30991be80671bfc01981af035a379237fcdff1efe06ac78343a7967e2d0437d8b28851b0a3437f83a6851b0a3465540cf838e033c3c189fa8f0f05f40bf8b1e8f07002c3ba477b9a9e029c6a643bb8bca0eec3e78cf9014e33fa3bac05111d20f361e683bb22b91dce1c982fd0ed243223b8c1c302c202c4197476d8292037a3b2c68d0e991d16a7c91b68e5713cc3a547298956010c91746bd89121af2392c63102fa24fa0b2c0f707fe4c840b29198800b00149fc423f800a08fa2dbc0050b6d066e002819a8e4700146db4703800a306237bc005186d1bd600289b88de7001442a46d9800a2dca35ec0051b0d1aee0028bbc8633001418c4693800a5392344c00527551a1e00294728ce70014a484671800a5282337c00518b119b60028a0a8ccf00146024517800a145a332c00519ad196e0028a028c9b001466d464b800a3292324c00515dd191e0028ca28c8b00144ef4641800a29d228ec0050a39146e002851a8b7300142dc462d800a32ca315c00517b918a60028aca8c3f00146094619800a313a302c00518c9180e0028c668c03001463445ff800a324a2fec00518a517b60028cba8bb3001465e45d3800a2eda2d9c005198d16be0028cc48b53001466445a3800a2a6a2c1c005163916060028b128af7001459b4565800a2e4a2abc005183d154e0028c268a8f001461d4545800a30f22a1c005178115060028baa8a3f00145df4515800a2d2a289c0051689143e0028b768a03001457844fb800a2b5a27bc0051581137e0028aec885b001451b440f800a2de21fcc00516c90fc60028b5a87d7001428a43d7800a2a321dac00517dd0e560028aea8723001466a4383800a2cea1abc00519b10cd60028ca68607001466f42c9800a337215cc00517850ac60028c82854f001453642959476298c5408a79151e0a9c54a427b9b1209ec6764283a19e318c1f2872b054a043400a87590fc509d63cd872484e720fc31994c484df18340618b8e84971eec3de867484930ed4682422f80da11b2111d10b1b36477a110c4eb0b1507e63c28a9513ce29c452a8a8114f210c43809066830309bc19a81f90302122482e41f9892a55020f9ce231fea049c75441ef800a31fa0e6c00516e907064db8b4083730014601418b800a2ce20c2c6370bf105ce0028dd082db001461c4149800a05ca094cbb30dfa1bec5d3412182522a5a077c0050ed9037e0028a8a8103001404040318972) (ReplayFast.packedGroup 6 0x3e0cc800f22425014081837100ea43dc0cc800f224201f40fa818127f61654127807f235643c40c99241003a09d4143844f089a1a442b687090c3a08340868a4d287e03b4173841b02010a1e03f803124161884526820c84eb1e246e58dcf092633ea127c199224201f4007818106e201d410291ab21e24dac121c44f14f6113203ec1ef040a05d4121837100fa01d40818893191a0e3c4818c4b073e2c8ca87883b10f20d6c17e8c1a8207003c36086bf020506661b88075050e518c168800f25023e8203ec07d001e18f41b8840b073e4e8c13a922c80fb003c31e837108164e8c3dc807508364c343ef826505ce1c7c1bd93931a5a0f4c8d58ba0801f0dc412790e121c60dc4153800f0406065a007c2a70c6e3864127807505a2448485684b7054e0d9486a8371041e48fc9b586170332003c2a68759230a377c165807d149e0484816436586e243848909286854f093c1b890e122420dc4943808101be08040cb424fa2420d941b584b5049e1cb41d483a5190202040cd82a687530dc40cb90e311dd093e890836b096a0d94642824f22421c64127837111de065a127d12106d612d41b28371049e0e961b88205032d093e12780a8872b1d2c1c8436b86e20a1ca128197040251321b2d12106e211bc0fa8287191d03a6183840501d10d5e3968318868308dc3bf8fa486770f8c3884323aa3e42fc4a943118c1a230440e92b102b616b429083a90996220a11cc23903810c0e15e872306061da41048af707b24ac4415909d06223e8c6054311a75a387c67343038e460c0c1048ae086070c0c7d18bf68607387c6618723057a33043079245105642749d6820503810af6391820915860af43918c430f8630ac11c92b1038220ac84e8e1f0416311453193ad1f462f5215ecc430e4630fc11c81c1057a298c1818ac30fca31148998705081618e41f08c2b256220c440d882b213a181c8718bd507fe03dc0b2945912ae509c0f48b9712c2306c14f817507ca44d42df846119a61672181c2090e450af610587228473081439141d5987e33843b48cbe839f0fec0bd8779107220ec40e887926a20d6c32583a50c1a07520b9cfb70f823eea062c11f0189055e0a4816c822f017442782b0818b0b8c0628540815308e41c880a90c060e0c100935307ae045c2a382fd03fa19241ec815903760c0c40783fd02ae199c0b983b32136073c05c80c1219e150a0b9c391022e151c1eb81571de6199a0abc30307fa203c1c982fd03fa19241ec815902ae150c1f28173053e0af40e7882b10ea143403f85a8857b51a42a1417387b20bf4407830307fa055c2a181bb07660c8c84d821b039e02e41654157837603041508ffe822f08040b940a9903e0e4411c80a925ce2d7498387630bf6055c08b85a30572160208bc821057a4c1c2fd8b5d0ec64d0c15c81170aad0ae6866834082af02a497393070bf62cf45ae8763268608e441085830c32187c31485fd133e056441788c3262a01fc33740a9815208e43cb40a98336072c1068605072220849a180a90aca15044cf882b10ea387c03f82b90a1a174a054c0a907ba066c9a181cb018a03ac1f482fd072605640e7882f10e2055a11cc2390c9a079ca2842ff87f606f443f829f122d0a3e205863d25fa1f7c382878d09320c3a0fac28f0fd207d43f98e5085b7338c95b8c6a859b0b6c5c0423d8f8e08f462642c796861f945a0404b8416012a156c24b055909761f293e480970804103835704ba08e402582c709be1e34164818b0c66100c55c882b1256530c3eb42c7932205b215fc4bd0721097615f82c71322081c1668d6d039a137c0b6851f0f36056412e8faa859b012c1b99039040e08e418884de858f264415f82c182da0e5c0e642bfa64e0ee46be425d84d20acca74423983361932025c20b0336012c3264107a04a1ccc813404b8402264411c816d059a2ae4415909d03160b24201950f1b5e05d4078810705820974025839d071e0b341f0860f132205b40ac8ab9105e21c40e6883110c20bfc0dd83650a3e1e6c16394cf0ec61f041d88811057e0cec05c83f50c8d0d9615283e51b1e0daa1abc991063108e6166804b04720c4689a82010c1e0e741c7899102da07340c585b30f36148ca7742ff859a012c10585ed13221efc39187850396028c1f0839d071e10340ad8d371a724d9420d882f10e205b40e6886306560bec89e879a85b72db43b48b52859b082c12a4231846246da12ac20709bd08e615283e505b6363c02587b906ca04d416641078096264412a81070581012e4c8820b03360c440258547187e1f9492a854480970c44105819b04020bfc4c8839525763524206804b0cca1aec2bd86d90c1e2ae4a67882b05f60eac84e838726b205d42d7950f0bd60d5a025c1591a9210341da804b04721f943ee957f057108e69cb87e5081d012e11c804b039a0e5c79043b58a1e150c1cb9516872b0c4410582ff040e0e541da93970a010ed6103820b03361f943244311881a175420e42ff93221c6c17f430193960c440ca42ff84160c620c2c6130972061216dc40d25990b0620684fe818b031432080c70859031606280c109f50ade01a84cf0912049c8e942b18d4e499a137ceaf1cf60684743421f82b20574570421d987e05643d941bf8c223a920c7c299053a0dcc8c340418dae0102095d033206e)) (q (ReplayFast.packedGroup 6 0xb0e23b807c856311d403e42af88e601f2140c47100f9099e24b807c84bb125403e4247892201f2120c1bb083d088e23d83a881d30e6407441f788fa1f9a0b2c39f02c907ce2438a8683c348a450c41df805e1af202ec05d056105c6346872882c7092c6d641039e9e040c73e414b8d1a091a086c7cd041d041e0d6880a81db121403e40db8b6a01f205bc06f098902ce14783908163081c3b64087854a0f9420383d2809f021c03e401d809e1a5400380790d82490427189af050202c400e90e1016e04ec05982c306f20b144e88da3061a54c41c340b38166041c003804f248202c434a86c1135e02dc09d801d21c245ec10385cd055e03b2059c007009e490405886950d8226bc05b813b003a438438580db22f602cc7e685cc820f001c0279241044602c434a86c1135e02dc09d801d21c2126c27180790e1619d4083810d01b2136c29785f909de02ca086c281009e1a54229810d22f64acc7e5826706fe05c4019410d8d2a013c2298527000e0b0c1bc82c5143a368c9358032820f001c02792410446126c38585e10bd213a43a381070ca60e4205bc1630296037a00ec4e304a602c40b18007009e4904111849b05021a5436089af00f21c2c08682e705da052c06f813b003a036c05b917b07c629aa00ec13b02e2013c00e803282e3013c34a8007066607641208169058a32720a5c6370d2a013c8c280072482088c24d8652803b001c100813b21e6064c1e9801d058a077a086c49b0e8e041c1be83908167041c0f040b181621a5402780072482058c17782e50166488c7b486c1021a19d2083d18903e6041a086c9fb021a14bc0c280de8163001c34a804f0e1649042718223050202cc91180b102e2126c36089af00f2052c7eb9279015604d4013939b06ae07fc8ca417189361b044d78613029713cc3a3839107e61cba058d0e10166001c02792410446126c27182810d2a1b044d782eb1a7a013c34a80070286004c0588da3066605c412040b3800e013c920825d03ee001c02792410446126c27182810d2a1b044d78033000e013c920825d0296490403c80271cf202cc292859684bb058c30880df021a138c14080070d2a013c92086c1135e088c24d85630ac2177c12e803380660fd212ed0e1009e4904360869503e20ddc17582670ec228b433a825d04810df68c2923e85d70bac1be90e086af14bc27987ee83e7462439a873b205107863a3936d0721058e08f8007009e4904111849b09c60a0434a86c1135e1c2c0f0816303e634f20b1c163000e013c92082230936138c14086950d8226bc7118ff7034a3dc20b1c1e1023e001c02792410446126c27182810d2a1b044d7870b02c604540d681af1bce0fcc0f9c1d923c225c421e937101d5058e0f0811f02c50786003804f2482088c24d84e305021a5436089af1bbe34f40f981e10ac607de2a88fd683c3001c027924104461a5436089af023e126c27182811a7a0fcc0f881f7231644041994163800e013c92082230936138c14086950d8226bc03c84010156009c229917f03c2058c204403386ae00ca200c079009e02ac01380072482088c24d84e305021a5436089af09b61004204c3570066052e0a58fd6880302ac34a9201130610f4115925e87f3194411042bf80860afa1fac0331b0606840d28de887e732e40d781a31eed0fc636086b5004904ae095807c8337080c0cd4181830212dc03e43ed8a0601f21ebc73f1e550ee665f815b15e50d5e0cf81a7034637c219bc4d11fd10c66105819a857f1ef4227428f8e5a020406f819b0c9a0afc205828f039a0d5c1f18d44851f1cb418c826908161cb404080df040e08041f18991083a062c26f860507f605ec14792e103724eec1228d611ed6065c97e863d0e0a1f7c3c680b510ee21ec40e886926a20b7405c829f066d0a3e396808101be08044c8851f21c6062c302817b0d0e09a420581b92776091414784dc876b081c06f42bf8e5a020406f819b057e19321d5c461095d0ea61f586f7116600046d443a587d24c9a0a0c1cb023e050408c820c82830f940ab81cb023e4d0c993820d0c9a07340a0807f055207160e2807f0c8619a21bdc5fb0c1e1834983864a82330dec08c840502ae0f640ac86470c1a030c4cf882f105206c40ba8fcf01e22e3a08cc3e50396047c08c437b87ca4c9c1b5c08503990d96a43923886b705640ad8b908243048454442dfa48a0564a1142d18f360732153c605072605b2143c4170b921e140518723000a3d52095c12b263a38dc23e90308113022403e41f5896a07d403e42758f9e3ae42668eba804b12cc012807c83df020406f41e9886201f20b2c22b297104063ac94ae80fb07bc13a8287191607a46428165020232340f7820516463e8c5f493ad12be20e403e8c76850f4b540f741e983de07a496a8c8a83d304043f28c8c82cb0594538410183de08140804165841607ba080c1ef1646343c899840b04161f3410490e30f1a1c1435b8a7119162b445f483e10c1e0ffc07b8165050e2e9460d83e5020220e441e881d10d24ac49a882df18f202e414f82152aea1e8a080c0f707fe4e0c0f4820f02f60402143cab91056427443a8c41189644d463d938321c62fa213ac20915a1093e2ef85e6833318d43d2412d93363c2a002c005025a13da081c4d309a23ce2080d135189501f640e88a326a1) (q (ReplayFast.packedGroup 6 0x25e0398fb508a222348a3869f00c201ae7cf8065081d00f60398fb50d3e0184134809701be00f4207800184d200042338fb6807b1a7c33e8899113e435c47c84570a16170c2998432807302440398455004a3eb40308fb50ae200e4134809701be00f434f840c807b01840398fb50d3e19f444f88f90ff6115a01cc0610b7a15c4048807308aa00947da869f1f5a3ec40588ee500be27648dd889911423a5c42c803d00d63e7c07e821101be0264a26814900d205bc1608f5f1e1e3eac01c813f074219541a780f304a103f6048807308aa00942b88fad1f623ed40588ee500be46ec09c8e9680d73ed4035811f051e1bd2058c0610ae201cc7da869f0a323a5c228888d228e1032048c0610952383c0488fab034606a47af8f0f0aba26240588234812301842548e0f09363ebc0398fb5012203f40ef829705320bbc132818f06e20e6c7af819d1e1e01343d6842a852f01cc07f92cf0399077e7078fb11dca049437a81718e763eda07ec0731f6a3ec404fc9070729024603084a91c1e126c7d78fb100e63ed42e1855d0ab63c3c7dd802d033a19ec7af809101661d2c3798801259d024670780591f6a1a7c1348299135643441b88ee504ca3ee2030c0731f6a0184707825d1f6101860488fab00e63ed46ab8d551f620de41728fad1f5e454c0218707071601b47dd809f1f3e3ef43a8826900c211b402d857f0cba13c44ac844e80c301cc7da86a10ae216447af806106b22452048c0731f6a0e3c7d8837905ca3eb47d7915300860e2c0368fbb013e3ef43a88269052e1a7485691e30ae23d7c1aa8fb70f261cec45d86ca80e701cc7d780911c1e12b407e8fb105023eb40b880430b76459402d40fd8122383c25680731f5e03f47d682811f6103f60488e0f095a171c6ab8d551b1902467d880731f5e0b9c048836d0b7e03f435486ad1f7a3e7c1448fab0352068c78788df1ebd03f60398faf05ce0db42df809104d2129c7d6802f00b226ac772840f1132228486b88591012022c08f81271d2e077c26182d91ebe240416980fd049a3e7a0efc42d0d023eda0b9d1610889024604880731f5e0b9c2538fad06da19441c8868b1b263edc0b9873d03be02145be439185ce452c3728fb90d321ac439b8fbd0fb63f143e9889b16fe0e2645a8085086d0db6059809180e63ebc17386e1094e3eb40488ee506a600bc02c8fb70d021334216889711190d4e35286ad1f7203fc7cf435183b2545216cc36306a50246396812503be3eda039cfb1235a3d7c25084811f62355c6aa84fd1f5a01cc2668fb680e73a540398d571aaa024432889f8812335540398d571d2a16140c2838b1f7a1f6c7dc87d3195d01ce35991ad0942355c6aa8fb106da01cc77283891d2a13f403685851f5a0d441c8809121720b648db92471f7615bc7878fb70a7613342ff439186a23ec4250839107da191a1a8c3891d2a12846ab8d5506a10e267d891ad1ebe128424040739f6246b47af84a100e612021a9c19d1e1d01ce2508dbd1aaa355c0398351a68e1722039cd571aaa13f47d6836d1f7a12842798fb90d4601cc7d886b306a246dc37492471f7619dc78787511f6e14ec01c86ef099a19141a943519aae355427e8fad06da3ef42508fb1235a3d7c149828b1f560d441c4819f0c323c3c2678b991d2d0b667dc8fbd1ebe03c440983ef05260a2c1a883891f3e0bd416c862a87df03c47d88e0f06fa04947d680df1eca012409d436d89420db2048c4a101220db62c785c6812312843968fb1235a1acc048836d090646dc0b9864d01520fbc3e44483a35a3d7c25082930903383c1be819d1f5a4794787436d9f7a3d7c7cf835907121812048c4a109e6355c6aa8079215a4fec38d870d09d202448a680411d3a152c2e4433d86da0cba0e7ce6d21060b9c83c40d1839e295419e84271072207406884e514750fde04480a107ee120472184d11c91120626784d31cbd0fde04480a107ee3764221c4cd1bad0fde05080891bb90d8610280de867b037c51f8a4714860a843808209067a28ba19acd0314c90c66a529368849316fc2308ed8839f29f452c8a3d14be110c54c41b594f229543808a94826b2e041ce8c6c81ab2644100831907ca51f41fb841d041608ec10383c1049208ac11b92bd017204d409c80d50e9a1d2435786e9031607343438db106c206e42538fdb039e0cd42db81b4839f18cc30284df048a073a1b0c68709be1cb405481b926a220ac84e9459142e0d8495989950c5a04144a1866e86c321d43c687a729ee0c4c0ba85b706c2180223fc6b92ab111f61f083df156911ee44f840e88f31adc46d44778ec6427c16643f5999a0fd45b7447588e22a3a239cca91812338c59f8af312be338222dc45b15f911c61fa8a4a88df0b94158905888bb4194076908a88b70fd459f408b88de022a22cc46f0d91115e23786cc888b11bc28b443988de147221bc46f0a3510ce2378432886b11bc21c443188de10d2216c46f086d107e23785b8882f11bc22e440f88de116a206c46f08ad10262378458880311bc36843eb88de0faa03ec48d00f90fd6363807c87e7123c03e43a9891601f21c3c50500f90dfe288807c86fb122403e4379890e01f21bbc49300f90d5e2d8807c866716ac03e430d890601f2176c48100f90bae23f807c85cf11f403e42e588f601f2162c47900f9) (ReplayFast.packedGroup 6 0x47d98f5f1d32227444f88d711f2107c29980170146081c919897704d2168446e91f71f75016e02980970032127c7d784ab1f6a1a7c7d880011f660cfc7dd867b00b63d7c74c889f11f21cfc22c405b80a60cfc7dd80970032127c7d784ab1f6a1a7c021803900023ecc034800f21e2050c7cf8065082e227444f88d711f2107c46e853304d245b40fd809880a7025c00c849f1f5e12ac7da869f008600e40008fb31f56069c0d68f5f1e1e02440348143113a235c20f853322da462c02990f103f607fc3b640539f5600047d981ad1e1e069c7af81430032025c2558fb50072127c7d7869f0122227446b841f0a6645b40ee81db00d2010c8c591e1004e0c1c1a4927d24d500667d68039012e00047d9809f00a63a5c02f8faf00b6024444e88d7083e14cc29b8f0f03b251d48f080192529024601c840d012d016e00080971f5a014c74b805f095e3ebc3568f9f051647fc1a994f700b5017e04b805f08c2016a02fc091012e12947da80f300bd0246036922080bf19f404b80011f6609a4939913b1e1e23cc608836303b2435c7af84c30866069c29985351f56032c05140539f5a027c01c8fb1012e00047d98035099e017c772806700a614dc787923304d202442528fb508a2435c47988ff080102467d6809f00be3b9403380011f66025c01c80351f62133c02985371e1e48cc1348faf095e00641458fab1f3e01943568417114221648f4824d117a0d3c16989051ebd014e029841e80bf3ec426780b90072025c078916300be024402d409f80723ec404b811f06d204dc09c8ee51d2e133c02f809188c23eba02fc05f02e6102201cc57106d200e2029c8d5086100e6029800100723eac0558f5f001e3e7c2b8805b016202447d786a7013d014e0558f5f012e00e47d5857100b6127c7d78053241102467d880971f5a03e474b80b11f5e12940488fb4816300e47d580970002115400c80b081f302ac7af80391f5615c402d806700023ecc60894571e1e09a414992731f6902ae04b80011f6615d47d784a51f6a127c7d6867d00723eac42992811f3e1a842b88fb100b623fc033867f08b23a5c4789457109e09a40bf91a6807315c402d80671f62025c0008fb31aae355401c8faf094a127c2798fb51f5a3ee447f867d035a1a6c33f84591e1e3a5c47a803f015622d401381471fae0fac0f184c3054500e604b80011f6615cc2ba8fbd1ebe03e413480fd070200e47cf885700ca1ab423d40fd80023ecc2ba8f5f0ae2482402d40f980023ecc2ba8f5f0ae2016ca268e7881970cfc7dd40b180023ecc2b885750162014e0008fb30ae615d40298fbc81631c547af409780023ecc04b8faf058a3ec204bcfb100023ecc6ab8d5501da091c7d684fd1f69024647f867e80730d3c1c0803880e7093c5074061a2c210da029c3751ebd00f60ec8100807347a47cf400180e63ed47d8873f0002383c01e80611f6201cc7da80391dca049402986f51f5e126c7d6867d005e024403c8437117222dc40488f90ad209a48f98fbd0d3a1162048ce0f00c201cc7da8f9f259e1a84045925708ad00e60008e0f1f6201840398fb501223ebc24d80391f5a3a5c33e82b6812301cc7da800101224b3c13480ff007a4ecc8178e0f00c23ec402c840f0712226a01cc00100e602449678e0f007a018401c85bf1f623ed424d854d1f5a3d7c01782d9098644fc36983ea81230004707803d00c200e42df8fb100e63ed40488f9f01623a5c04b8faf093615340798fad1ebe00bc16c84c30d2d025e0488f9f0002383c01e80611f6201cc7da869f00b23edc33c845721a223c404b8fb8816302447cf80011c1e00f47d8806100e63ed4093802b03e63eb424d8faf0d3e016469f808b1f72200c04bc0ff05de09948a3818f06e2105c9088fbc812300047078fb100c201cc7da805701223a5c093802b0116201c47c840081230004707805700e63ed43508061007216fc7d880911f5e126c7d6867d005e115c34b88f111f2130c427880705b2139c0458f5f05a6047c4804091800201cc70780571f6a1a840308fb70cf2115c035c89711e1000603080390b7e3ec40398fb50952128c02d8fad1f5e1a7c03580011f6201cc47f406b80e63ed403084a31f5e1a7c01c85bf00b612a47d68fb104d2146474b84cf08a222348a380b101fe01aa01ec061007216fc7d880731f6a00f425484a300b63eb47d7809104d2032c28c80ff1d2e241c2678222812301cc7da8061007a128c7d7869f09523eb401c85bf00b63ec439f800181f23a5c28c8001239d00f67d58061007216fc2e08fb100e63ed4707829d04fa00f47728125149606a40d1820302763c3c7af8351231d00f6707803900c216fc0d481a31e1e159c7af4039812e02447d6806100723ebc2518e0f005e01cc7da867d1f6200f447990d708a244fc21a8e97098614cc03084a31c1e0b647af85910b8503ce34d809f89e63ee201ec097007a00e47d780731f6a02447d6867d1f62018427989071f721a6c22b4097807a02447d6806100723ebc2518e0f005e01cc7da867d1f623b942b4880521ae10d429991c2807b018401c8faf0946383c7d880731f6a09a49678d7b246e00f477281250096037a01ecfb101fe027a01cc0911f5a3ec40398455004a00e402d803d012e146474b4097807a01cc7da84cf012e03fc058c9070445))))) (q (q (q (ReplayFast.packedGroup 6 0x43c01140838106137a0bfc0150eb206520b9c28b05e50516309927c827f04fc0a29077050242020a2c379056241b209fd063209a0b9482b403b86fe0e1c654400f827e1b7480b80b3027e003c7fa868d0dfe1a2c771868f027e3ec400786df04d2401480d803b0f820c7442489c7121214cc114403b807640120a1c6fb192d04de0a19004807700ec7fa8fc720350196032845e8127024c04c405380a6414c72182ed208d014e029807d058641a2029ce4f055e396a011c14520ad003e149813f0d1a1b7c802800f1afe404c7148d81028646b47ba819d1e4e483401184ef011d008e09f868d05261b7c00790131afe40140a18e29235a3dd40ce8f27051248346c0817300a6008c17a81b9026e2fca047c4e913f2023a0b9c68d05261b7c007813f202640147148143235a3dd40ce8f27241a46fa0b7c2b51ba904de09b868b1dc504de36f86dd027e0a4c09b816f02e3013c714416f951e2a5437d90168287050c7144145a0da0b0c72f41378dba04da0a1c2c3201504fe36f86dd0d1a02cc37f813f06fe0fb41058a78827f1b7c36e868d01661bfc654838704162a3a09bc20b0165043e087828105ce3922087d04d06fa3952080c25d0162448c84440fd9be60b946f640fb9f260df47c340f9a26a31aa079c2c31f19006600c906f1cc60b0c82c40cba1020df473540c986f20fcc72f40b186fa0ddc82f40198032413c1738e4a80330df400c401380262dba056c7cf066e09d2055cae302b20296616815b1589027e1ad8ab4813341f483695711f29025e007900720260df4715408b8bba177c0454091a34a0dd4690408ba302166a041c15902ad01de20893d3016501d61ab804f036d01ae3c2800501463d52031cd8b0e7a35fa030c4232641017e631820c80b738d4092901c80af0c6c7a84053844236f2026c7652aa900e67658dd904ce3b32017cec11d9a0ea4765402d9c9a0a0472c402ba0b641c41618e648033395c1408e62802f18dc8d080af22d1004e5ab87911705003e007837701da3892007ce2900fa4012001c0171c1e000c7af8001034a3eca001c01700023ecc70780031f5a01f425880011f66005c70780031f5a355c6aa80771f6206ac0d78f0f1f56004c74b84cf024e003a009c143008a25c401380ad065e0cf4855400f802e383c0008fb300063eb403e81af1f56003c7cf81ab1e1e3ec403b802f002644441a78375088a3ef445988b10d56435c4878431085a16b49184013802e383c0008fb300063eb49fa807c8007005c70780011f6600b400180171c1e3ec40008fb3024e049474b8ee51822016a001c0191f6a12747d78013002e383c02c80011f6606ac0d78f0f1f56003c7cf86ad0056228400188090a66014c045402b802e383c02c840e8007005c70780011f6606bc7d5802b1f7a0dd40d58f0f0286016444d889d1142205446b8809083e022c2b88003032e39e40f380fb1dc900ae0008fb3002e383c0d58f0f112a465c2b9802b113a3a5c46b91e10a66107a009c0191f6a1a3400b8e0f00023ecc1348013007212747d781ab035e02147878fab009a003c2298f9f0a661ab402b92271f7a465c2b9889d11ae107a02bc0171c1e01647d8872d00c2103a01cc0171c1e00040168fb28027005c70780011f66004c016c3771f61004e261826900323ed400b8e0f093a110421e8faf1f6201ac7cf82710d5a3eac0098fbd06ea0e8400b8e0f00023ecc6ab81ab010a3c3c0fb823508323b9403787708027005c70780011f66465c0d580850106226478781f7101a08d48f08ee503963a5c00980a50191006600b86c5003201ac967401980c600e400c805f11e223e4427802d00ad017e00b8e0f00023ecc13386c500be100201cc01700021b14350869d1f3e3ef4007829d21f100b600b8e0f00023ecc133843d005a00ac01c8f0e80af201c031801900ae3e7c035c0171c1e00047d981af001e3eaa02bc0171c1e00047d98267087a015c0d584e72436022c78782d3069e08d40ec814480330064031c6c5002e00040c04019802e383c0008fb3003249ac02dc1ab1e1d006600b8e0f00023ecc7dd867b003206bc7d5401980323ebc03b80171c1e00047d982670d8a003c7cf92cf00ae1a84a0e88f111ee213c46b921b03560d3c787804d222243c42b8841f0a6607c43f091e11bbe07ec0ff80de8033005c70780011f66099c36280590d3e06ac0d78f0f1f56013400c806b2839014e0158039a3c23a5a00cc14304d24b3c03a83711ec64be4a3180270556043a00bc0011f66025c01c80190956127c7da8faf0d3e014c00b834f00b6018c7af800f06ea3e7c7de8065082e227446b88bb083e562c29987511abe3eea031c05b012e006424f8faf09563ed434f8fb100023ecc74c81a1113e3c3c47c926b1f7619ec0b8845880b7130c02d80970032130c24f8faf09563ed47d88f5f00c61bdc04b80190956017e8d78fb480b7005c1a78053012e006424f8faf09563ed434f804300723ec4000800f1f3e019420b889b114222d442c91e904d23b9c08f8444802f025c00c849f1f5e12ac7da869f008600e47d880011f66005c78781a11ebe024444d889d113e22d446b88f9083e14cc29c8fbb2ac6130c39f8401087209a408f8ee6802f0064021805b002e01a487881fd233d005e02d8053012e006424f8faf09563ed434f80391f62) (ReplayFast.packedGroup 6 0x1de302801103160b2431989430bd9012e002807f07c618143a482690d0e01dca3e81b925a2012a03bc0770e5a0014054851f0012037c302801103161d24382820709be183c04187010e9a191c04080b92ada20ac84e88650ef20c3c082807b0371020e39680050152002406f820709be183c1ef86050022062c0bd87491b1624a43e280c7123a249c323909d2136543c3bc92b10c4e19642ec4081810201dc134872d000a02a428f807f07c61d240468331010502366bc902a81071abc00480df040e137c20c851f0c0a00440c5817b236e4f6404189291d0e1c040cb864709c24b6c084849d094e166a041c51f0012037c4aa80c71aa2191c1e984e1064a0c12040c07704d2001428f86050022062c00480df02f64cd46818081040e137c3a684e11dd6191c8d580c71d2101de134872d000a02a428f800901be01fc1f187490f82362c03b8007065a020420c83d3064a06b409d4081a76a1d3203bc00901be09543b1800500fe1814008818b0e5a02a40bd83e30d12020417d80770699020600282690e5a02a41ef801103161a240de86050e921c143d7808103720c3c1509288810300240c680de80ff0014008818b0c0a1cb4054816d00fe137c0ec862280d705ec00480df040e137c035807782a20764aa8406b8c1e0f841f1839f083a0efc4e0834b05221d8c49487c50172247409d909d01e20462025c2451fb100164c8800901be020c10384df0c1e05b402581b9002200140c58d1b0b65001603b80830012037c02581b9000a147c10384df002219cc0b682410c8e2ae4415806b059218ec84e800901be20846d783130101020e00488210c99020614380f115ba204c1e88658800b01dc4c880110012208406f804b037219cc1f2840500fe137c993841d01ae0b041bd816d000a0b2439181cd29864914415892b213a00440c586332a1e346c3eb81750b661e3431d852503ee167c04485a705bd001600480df02da004402581b90ce6002406f83e5264e0b0403f84df07b2035c0ac837b248a20bc438832707620cac0e6882b10ca101420e804b03720334002808104da530c16e4081858205641ec9245105e21c4195821b039a20a40d881750012037c008818b1a360b2c3a685b302720202035c0110315001600480df0e5a20840358287000a028c3c2857108c23d446d08f49086e02344588df7228e01642044081801220842928a0d030608c46b7407f80120ed202fc76527d100a684c800b2479004640b80098022052400482d10022052400480810a12000a008c029023e017c00840618e36259a008c02903161814040872d01521efc08f80291c3e0044077820f0c7605240b683db054e07741f381c305fa07cc0bd81fb0f1a20940d881b702a205742d385ed0c3a14948d2856b0ada198c4b2854e8023020439680a90f5e387c004814909be1a4c23e860f031605b428f82c90c0a1a24990863305fa20ac84d8061076642740dc829f002236ba014c0811c3e047c0f3808303fa01fc01484df025e183c0ab9245105621d4164850d0c0900a6040872d01520d3c041945303c500260408e1f023e059c041820d18c6059c041811f041a4b9c326814902da02040b3811f01060834973802903720734339880f059202040b3811f010608340a4802903720b04a0581dd07ca196c0c58647037a03dc31993ad0396182c17c88390172134405d84c9017e247c4a98883252e17b43a9861d03ca0544a6f817702f205f400441f78b7a149404841ef8502380a0b3c0811c3e05240f7816d03ee062c040872d015205240f7816d023e0834a05860505fa1e34077897707b60774153817b03f620940d881b702a205742d385ed0c3a059c292856d0ad6469496941fb82f61ebc16a81b9080e0bfa0fbc60503e7062c0ec842081df05240b682a70ae203bc0c592d70c0907be040872d015207f40ab84df15720b24302882b10ea143403f85b283c70e0c041860283bf0b1c59f41dd83ba0824027811f27b607ba0eec20906d506ae0d581db9dae049479341d98c660b220e8cf750e7e3de20e5d4bd1b5d07161f6803b151d06ee0e481c7004d06ce8419059075241fa0d7c41510162eb20d6d2990e9906a61bb82c501da39020d3c9e7060607020cdc6eb001e43120cac19b0fca2a3c0d3819501bd069e06f863314ce250ca088a81107e08544988a89298623b20cdc7e5151e0d84522840301be264453c860d0396298ca7781591512085454089e70f0a028c1918e9d1ea213343a4874d1e821a3450b4195840a29120a0d515247104661fd934c81cf05f40f640c58b7e48fa041c19502320504100876d03fa037c07380c501d601fc9ed80df0106171c027823f1cfe0d946ed40e7823207140734141816608040fe84df01be0504100876d033607f410080df01ce468c94e92a3018a020c73d419b85a2000a0cac20103fa137c06f814103dd046610081ee81cf02cc07387bf03fa206400280a30465039e07380df03361932073c1fd09be039c08c81410a8504660fe84df2686046428f40e7823e05240fe84df056619341f49343264e03ac0e6948b01ce055a01ac5ad0c12056c290862f037605f4201842729de212c684883910761e3c40e88c110521ff40e8853f036615f41888685006a0b0c21687f70ed5063e201872480d71c8c2e182a900d5043e2d68a808047)) (q (ReplayFast.packedGroup 6 0x2fc133826b0e9a013c035855b2aee09c401183bb015e09d467d40af8a9204142fc80e5015d09d60538d0084e302e409980a104ce09ac3a6804f0ab655dc1048e2d014e008a136c71b001909ae099826a84cf04cc133826b8dd60a148fd426784ce02e409980a10e9a11d43fa8a8e84cf02e40998089149508c6173830d1f25088e04481bf809e292a09bce3b1c720b9471f4117819204da065c0cb044504061fa817d08b5032e118828106f2403a036c06d1d2a48ec3a540c981920a041be8e26819338941739002813301b44fc923a811f1ce480a405d894e1d32011c08f00ba008c04c80b1a24654d402481768133026471782e705da41f409c805d0046023c8f28f4f1b9a362c05f8093033a3e540bb923d01de213204cc05d2021024e024923d01ca54d2047c05d011e395472f82e51cd5023e047825d05ce41da047d081061a41b203eca49148e0654517405d80fa017406480ca80fb0174049808f00fa397c07680d71cd101f602e8093011e01f41be80d720f9024e67e837d1b99023e717805d0102362c1be84550b4e1acc04c8109033a3d3c025808f0e9101766c58093016201740bc82070972042406389590b1609b202ec09300ba02c66e98db30d1a1e0202ec09300ba418c35980b109d21d2402540b180ba045c82b80b10126418c8d68f890212362c080843f037e06740478f3e837f045c82b80d7016104066c5826a80bb042408b80931b16017413381bf224642041bb810104d7035c2c542679b1639dc0148105210217e41bb8549211101768858117012613ac2748267215a39dc01490811b4e0ddc844855b21f63f4c781908d1fe2423c7ac805d21462c02133c5e1022e024c23480812ae204e487d91231eb206747ce411781263924735868d022e112c22781050016426409d813901bd045e3468cfd1b1605dc0c28049245e15240bc40938126392408b8e69048e397a08bccfd0d8a362c08b858f205a035c72f89f90e7e39bc3a1939724b5045e67e86c51b1609c48568e2119fa362c88590fb1cee38546d38df5020a156c2a481091fae39c42fc8de1160213a442181171cdd024e12e826b011209f404990ad04ea442c87d8e77020a156c2a48f4f033a097413384551b1637347f78fb1210e02647eb8b010d723c044219085109e220213acd8b04e9024e12e826708aa362c09c8585012637340c24093a1f6112c32e809284fb0974133907c84eb3734138c26d0a920612136c177030a012491786610cba25ac298426b84ba415a0fdc4a912e9048e3ae806d1d363c9c6958d271e563c8c73d8e9501da133c2708f2914f2048c0fd8ed684cb099417283791e6d09967a382811e79096e79182811e4903f607e8dee84872cb41c7839f073a30ac62b8ae119860564a21402d8486448a015c02b005a0df417390508447088c80a4255861a0b946f74251820a031c914424f8fc206c49b3424d9d963b0c1408ec884933b1c1578ec08487041404042418d5e012a11fc765089d08d61eb8f26846714a42e24221844208cc1bc828120f108ce82782e520c908c6802900905ca400a10ac2151e9908b67448e8d05023a2a114ce051c020de47044223a0160ac48024221a10611bc83742159e860ac479c42119d860de47684107820e040a06dc1e901b6414a0d4d49701010516108814480a7014c0d48053042a39141408e50842f0ccc8248f450a7641d210ac05305ce0df482440579ec2015a0d7c2cb035d084610a82470421085610a82c501da412a10ad055055e41aa108c14505d60ea4823420d841a012c2f78d96841b04ec025819b0459082e230940504b63c4a0d9c1b308ba091c1bc906084133ad480d81271c6505160a2905320920b9482e4145828a41a4158907a828b0a041bc9072800b051400242078dfe0012102d0db00090316062800480e701cc0024203866a001200bc01700090806124800483ff0c6400241fd88ee00120fdc3f9000907de15f800483e7299400241e787aa00120f2ced900090436086800483c7093c00241d9848600120e6d169000906fe0df8004833306640024185830a00120e5c783000907163fc80048387386400241bd857600120dcc76f000906de883800483630854002401f803e00120c6d36d0009062e8f680048307472c0024179a6d600120bbd369000905d696a800482db4b8c0024167a3ae00120abd185000905263e68004827718d400241398b760012099c5c1000904be2df8004821318dc00241058c220012077c2050009037e329800481af194400240d58c2e0012066c6150009031e3098004817f193c00240bb8d66012a05cc20b000902d6002861321fe04cc88340b399ce1e4463640a984060012046c00504120e644fb40838f6e1e146808ce9043e0af2040d23f000901fe39386c280f700ec0e28a7880ef15dc0d08df880d70824002404b8dd6003c371401187c60d32002c005016500260018d6904d609dc70b40058e921c5c00480df04aa1cb400280a90e921c6c0dc804b0c0a00440c5807f02f601dc035838f073e073403d92b30f1a02d443e883f2a1e0b2203dca170e9a1b6c1a0808912a101ae00480df00fe0354025c72d000a02a400480df00fe0f8c008818b0d1218143a4851f009607341cf8207083a137c1df83c3078a01dc10b807b0c8e1c04035874c80f74d1c50b87a72565) (q (ReplayFast.packedGroup 6 0x405c656802919521bf43e08bad20360f946a28d6a812300a412b8ca8811f077408f802919521cf409281271d663bfc00a80eb01de27f43d54077805232a403b873d0e7e409203bc02900ab023c65440298e9a03bc014803d817229e2014c0290db61b5402a8e1f0de200f403580cb012201dc08f8d3d03d6106420d822900de24041b3899106ea007c15687850601024608f812f018a078c69e85e103d6024410c8904819700f40358029019604bc0d880a3132227cc0b840cb8052007c0358e1f019501de09980ca807b00a402a803d00ee03ce6ef811f00d6007c1944077823e00a402a8101041e377c035817f01e604cc08a81ab00ee37f201ec02900aa04046ef811f1c3e1e9c4c88123026601ac01e813d026f076c6f341239c3e00a402a81010f4e264408f8ddf00d600f409b80ca8203377c08f806b025e06c419480150eb204540d58de7034204f46fe8991032501560148055020212b425281e4820303bc080812301e701ac0794123803e00a2080c78d0e961c1405c80ef1c3e32b46578b29080618cc3eb81a5125e01ac107881d15b206c49b28c9681e700a464b8b291c3e32bc3198403195a032c56c812f0332056c0a9405581720152065ccad15b2325c6578b29031e327a02ac029019652b402a84ad01e501560658055295903ce25280ef02c1032e9ed802881670e7c1a380b280ab1d2c077826c809b0a4c077804c805302e402a802903620d74035810117da01841cf8223216a0504059c1ad138101860358a79014604f479380610d8a048c12d40619e4e1bc43a580fb0246091c1bc8d2f03de3cea02ac02900d606c40808055073e04f405180b914f2013c6f34055820200a40d8835d00d6387c07780b914f2013c02a8271195a2b6464b819f195e2ca44c886331286314202aca791bbe0ca40758de7110e04f2014c0290e9901361118054805301340808291017203bc149806b17da0a2c9248029015608ec059840500c102ce11d806b020200a432b8061847a0bc41164055a872101c38d8172809b02e40778101009a01ac02a823f04da1d2202ac02900aa0e744c8822300c224049cd80f3001a05a202ac19700a9013605c8a7901de00a46ef804d00d603ac0bf82e100ab08f406540298052015484c8dbd1d2a01ac05c825d14f10156856874b0d7211fc11780ef053602cc1ce823c805342b4885823f00520152080c0b90e9a028453c806b02021acc133846d1b7a0972133c10104ce09c6279874884d701ac7d1941e84cf06c408086b314f2013c050806b1bbe03ac1948de7027a1d14374868f1f49040605c810084cb3c6478f8f5b1e923d042ac8f5082030424080835d020a00ac06f425d802a377a12bccaf0fca32b20d5c1ab0229095685681b705de06e2128c50b0186517c387419b833609049cb424d8df62bda124caf70f162b0a119caf704631f9457c414799861f946604045828e55348b6804509c108a6077819684470f0426a421d8a56149c2e242158a5a08ca109c5d11951084608485f880b301640938a4083df035c4fc41e7a68a14f459940e181c24bda0d2c40304e6109a03bc1a500ed073e2d68a1481db093412482c501da3afa017c02f0422091c0768ec4837f0e1c0f485548347073c0d1830d05ca398a0d1ce5704ba41ba0cfc785034e00620c8c109042504de09b890c82e3078c690416184da06a209cc4d1088504de293875503cd04ae09582e704ba3702095ccfb05ca33c2069c7cb0309020e069808281fb095c33a40f38256032c0d1819f1a9637b41408dea816b02d474d84e081cf1e1c62d817b166103961408f728107020c70140d384623e3c12e8f8c80af015c81f408f811e405a065c0cb1f0603cc70240cb83de0b9c1be8f808157213405c9140813f087405286fd013d0296052831502ba02aa054c0e5152d0226087808d13ce3d52041ce0905ca3812002c06b011202a493b80c90b2200ac04181910312001405f80b923be032c19d85ce819716440c88189000a02fc8ef80cb01a6477c1bf833b0e9a0872069c33b13ed022604480e6800b43ec3f1898902c2034c00240e7817206fa065ce5d1f621fac13c8371026d02fe07e80bf1e8e0b9c7a640bf81fa095412e8f42810700ac05480bf010605da05fc44d01de46aa041c02b0152477c05c82511e3648a426c91e1019249dc04183cd0b19020e1e583bd069a0e8418f806b14c6013c04140a9817e039c05487b50b22032a07dc2650429039e89480be819300ac2e240bf805600942c885c4816708a407d83f304ba3e0a015c133017202fc01582070e9a028403d81710e9a11d480a402b820a4c1c059813300d603bc09c80bf01720284082820f01ce1ba48ec83f10d66541c015812b04460324a9c422380262e045c18afd1552264431787d502fa0ebc5a940e781421a2c3478023297209ac09580190f82310c1cb8b80816704cc375806b027202fc05c80a1020a0e3c13386610cba36543458023016609ac00c87c127aa04cc05c8139041e03bc2d3822319ce039c5a0426b814209aa059c0a10046083c3d49507016609ae6de9099237e00546ef8a7907ee292a059c01900561f0405941ef83de3802133c13306890406050811681cb28ec0ca8a94817f02e409980a101de099c135874d0272013c05f8447109a01ec71681011c0902fe05c81330142) (ReplayFast.packedGroup 6 0x7f44f383870035003e435810909e613a4250800f01ae4c62000c74d0172042406f810503c600443a483e500d601140ba804100ca1b6c550805509e6118410780010f0a028c6b883c704461d841d08089004e06ac08a8dfd034204da000c1750082004402287490e2e042406f810500ca015423086db1542078c4c8830b01061e9c0cb8761011e00049158032811f4ae40f54055817201540f2408381721c5c27984610f4e004c525805b01e606ac6f1406583c2025a02ed52b02722ab202cce0b1f223e2c02c8e92808b0104389805d008a1d2a02ec0b90e2619740208afb0daa5414231800d08a600ac0fa40458172042435886b309ea13e48ce85ef001a02dc91e80c900a50046a4280b902ea010402e84b9003a17dc10180650e1a01140088a4a808b031c3b291be802305e4015801d021212e4063806b049619d40c287570ebe011400882cd0b9e0824031813680cb02e4035810903fe43ba02ec749017201040ba8065005601ac0758e1f00ba020c08b84f31bbe02a2041c0b900ca1c3403580eb1c3e0424097820f01a210bc6ef802909da4e6c3a684f31cf2035c17186db1d0e058c75b85791d5501763b2805d0895019605c8081020a01943a680830eca112c24e845304da24b2041c0b900ca0204082806b01d6387c0298097037a13cc1078ddf01a1019605c8081020a01ac0c5874b035200349cd8f6502d6025c0de8e7903d5010605c80a1008212b43a6405f817202a2020c0b9287a028402f80410212070c1078065094a1d742328d7b0fda515c91984e100d6007c01480831496043c6e140838172083c70f808301d202e410781e7025a023c0ad85ad1b862aa2047cae117ee2cb4661895f1981020e3c2826f039e019e0618ae080cb02e4a1e81e480bf02e4a2680a1040203d2020c12f29ed00de04e8064805b04ec2f887bb16321692013c5990671003e064800f0b8a041421f85f9043a285a010c2a10182075a005cd31087500263aa81668007115405c8003004e0024005810b041e2a245f6816d07d203bc4a781f7264e065c0f3822c801700240018027017211541ab800b004217140a2829103ca019c74d81ae8043002400180b900d62fb400580270e9a0a4436b82cb0e921c3438b85db01de02ac010803d070e0b8c75640218596295403e802102fa0392005c00300be002600180b908aa04248d080670dda010c05a400388aa029c22a8117010602e4891868d247a002c00480c90dae092c3ba85490005002601680828007020c8918105021217e404191230d1a555406482690ab614cc885814b097e01043a780090412013c00180371bcd0026041868d2aaa442c05c800905962952041c45503ea009406485c50a92156c082808302560b941738cf9030a04242fc84bf22160a6414e874b0eca08fc4e2871b001630941b98810810711540fa85c5004a157405f85490192023c72e8dcb1b920614885819d053a0a64041855f047d023e22a81f50b8a00942a4830d0d3e33d4679808f030a442a047c1f50b8a00942ad81a30cf6157405f80c904d21cb47d8884516010026011802105ce05bc00140018e920024000808f0d6a09a407f871b085245c46bd82630016101405c806b083a0f941f480171bbe06d2013c0b901410076063826902f200ac00e81c9038e49e41038049004e1f6403181b6803b0074053c1b70127031c048c06324f100760bc826900561f6400084b9018e0074103928b093624d40694079883631ca00ec0b902f20004134944d126a061410a849b040d000608480c704d2024403c801d0002037a00ec1c700a203643ba400184d2024403c820725161b04049801d1af612e4063849b0002162c12a400184f60002049c179044a081a00ec091003a081a047c08f000609dc13c8e2c811f023c0014091836e03fc0dc408f9716388a043c38f026a33045e58c0b05fa547c20382a5105603bc48b81c080ef03bc59640718b22065a031c0b900d603bc031807680a712c40294063897203bc03580b90212081c0e58049010e470407780b900d6072c1038049010e1eac038806f00ce13cc435808f07860f241f28207009205e48ed80630d1a129c357953523ba09048fd81b1264e4f4c3418a1680c7362c1038175018e04243a680632a0e1c7423c83bb0ef6067469b80a71a69018e024903d00c6244c0d880c5245d018e07783c3079217cc2d2838d00c6039c16d8f7a811f02e403581cb040e01240438109030a024c048875b2a0e4744047874c8127012403580b903c602bc2e2858701261d349179507207902460c280ef017201ac0e582070092021c9cd80c704fe03142984087819e21ac4fd8087029a0612047c109011e060c25c84a703e5023e077806b017201de07589fd283d015600689f4807b00f403b805500d6047c0148ca904ae023c97b840b07ca1074149914b28362a9202ac055023e01dc0148ca9011e0f9412b9507081610740778b2900d6032c086809102fa0dd40e840cb81de0f94205841d195204bc0d8913503c6032c1cf813d014608d2065c12f28323482048c0ef045208f40e8408f8052047c654806b01d60bc44c34055811e00a401d8054811f01dc08f80a1005200ec148806b17da0b2c010819b005232a45d887e5175d01de01e8029195201dc714873d1c5d01de042807701222da42059507011e)))) (q (q (ReplayFast.packedGroup 6 0x3efc07b83ff105642749ac811901f2083a00bc83717e5004e0008b3f197e2bcc0138ce2801f004c0ba800e802702e454b8109000202e48718a5d002629e40a48a950c162a3c37d806b147644c438295070f1a172c52a8017052a298c00f9245105620c443a87ff00320b8453380ef1882291200cc0010172004c03d8a8f08e21d0200bc001017201ac51d90e314ba004c53c8a8f0b9629541f28149152a0f84a8380170f3e27fc1cc8307151208dc1a487630efe002c5404017817200040358a3b21c629740098a79151e172c52a81d30212000405c90e314ba299c5258245151e44c4a8386b704c2004c53c8149152a1bec7f14013802602e400b9135151202e40778a4502922a540358a3b0c1e438c00c8a5d1a36298a00bc0b9152e007452583a5001d004e00b80b9152e03bc05c806b1476052454a860f2a0e1e345338a4500260fec1af8a63003302e41f1840b003a3514525401781de005407780130fa2006400b80010172118405d81d1151d005e05c80ef0fa200640dc81b7005a003c8c8817900d6000c0ff4015817246ac0bc806b02ee01c40318016801f000405c8a8f0fca2a52001c1090972031c1a189fb019e06142c5852b0372288422482068003016c05c8109000205d400180c703060c5c00a81b1001e0b84993839d080a26442fb83b7077a1e1474e802b0c4a097c12c858701f900ae06385930b1a0e1425d88c4801f003c00a81b100560424027800f01de00540d88b2d0002000c18b80e10ae2060c2d3817500d60714570824318ae330c307817b05ee50441fe8633185620e4aa8881d02a24c844e0822b176900ae05c8a80802b000c00a806d00a606da00ac1090172000c0c185c5000200541709327073a10142fb83b700564bfc0c8402b821202e4000801500060b842fb839d0306171437390ad0321005605c8e1f02ea083c077819700324d140278dfc800702e403580ef0002000c07582e1002a01440d88e1f0031005605c8175000201ac00180eb05c203bc3ac8015032600f45f6804f070e38140159345041d00ae05c800100d6000c07582e101de003c0d88b2d02f6315a001c175008e06c4001802b008a377c01e838700da402a00cc0b90031011670f80448033048400c4045817201ac0ba80a8805702e402381750362000c0358e1f008a014c01580a8808f02e4077800100a2011c02b804d0dda09b43a5405780a2013c007817500d600f41c380671bb1014605c817500d6003c5418a35032a387c542404781720d740ba806b01de003c00086f1009e377c01e8141070e02cc02380511c3e090a028c0b90e9605d43c28ddf01de23640d381b30442035c03b4047817205d43c2806b1bbe0504007800105220a4c7d88057185500ae0278e26801f020c103800f1c3e020c0ba803d03d200ac027807c805702e403580a8801f02e4007805101061d34023806b0a6600040a0829305222fb402984f9142e0b2c0ba89c100c21e140f480ad1d3a00ac088838703f1014e05c874d009a0002007c10901720144041874d008e01ac29980010b8a000c0e1817900a6083c0a0829305222fb410b80ed001e0102028c0830a6601442e28e1f02f2017a028c083010a387c02f80b9010a01ac02880eb02aa021c3a64051810a387c041805f0e9a11ac0288087850a011c12580d713f21d22042c20701071d3429980b080bf04240e1806b007a036c1c3805e80fb0e1c72140578436015a03bc4a3013101a600093ee8063031c0184065895e051202ec12f0755016e9ed800080b304bc8d2405580021baa023c6dd000101166de872a808302e41784033862a028c3c28033014a010456d8249008a2bd2020c041062a00cc05287850146547c418881b008e104c0ea8239062a029401a80c30146222c02a80b901d639ea02ac31518160acc0438d6c808f338401e80458a163d42020c033198100d6042825080670c543c280a3006600d43078159008204a4022803d01861bec741804705720b8462a404781722daca0d8d64808b0c540a181d48083183c922883110360f6c18a896d007a075406187e51986438c5fb888b00ed00d657080338172010401a80331246083c89a823115e500ce01e8033008302e401a876902ba0f6c18a878501460c8c005803d041e030c37d8701226a3a0c3ce82e128360b5c0428b7a806b00d45668323007a1bec63540358c0e1da40ae83db0ee60e4c17e803d10c600ce37d8af2805702e403480ef2a0100a608380ac804f063c01a401b817206dc25c80c70212351c235804f06fe05dc74d8cf319ea4c6406f401983ce065c3d38f7a802702e4533817b148900067d1800080232bdc0ad8cc0801f384c3c2400181de02e40848001018e12e48df927923821d3438991fb094e05e2000c0b9002205d402081090e5a01143a4870d0e2e01ac0aa80010e9a003c00c80c9041e1b6c253801b004e035c02f8ddf00520034276890100ba089c0b1808513224d1400980591f2d009e05c806b04d6011c00b401b81721d34000804102ea0044022806b0e921c5c0aa800f00320324253820f005608ec165826b065200540bf8263003601f40be802713c202343c289e704c9009e05c87a702423dea00dc0b9041e04dc3bb85cf13221e9c9a2801300b63b8200cc0b9005604bc0f091b70dd200643478aa500520ca400a8fa504c6) (q (ReplayFast.packedGroup 5 0x3240c3800f0cc2197c01789b3000200e458c402982f2007c04080cd007a078c02c846100e608040f8806f292e17942f180d5002e018c000802f001e26cc39082e9007201a487891ab1e6a3c2404a815700f200a201cc20100c6078c02c84610102525c039808b0f3227ac4c880cf008600fc014c08d0089003e00f820108c201cc017817900c60204066803d03e2525c06a8017001e028c069800d011601b44fa8157049e00a2017d0e3226a01f200fc0cb02f200ec00b8081019a035401e801f030248a4011803900e20934016401f82f20204066803d01aa007c235803b002e25d490f802f00e2036c570401f82f2005c0fa897500c9005e0d88017003e03bc027817700c6014c0db818d00b6011c49d847f02fa37f2029c063036e24ec0c6804f018a50a200bc01f0076013c029814900d6438c05a803d01de005c0388a9f00ea2aea00bc01f0076013c029814921c602d401e806101de01ac00b80670176008a00bc0af002e01d631880aa80cf00ec756406180d600b400c809680a7007c027803b00a601ac03a806100ce00ac016807100ee025e077804680ef01dc04e4075803e014c027803b01de01d404b8b29153e03043be80b107b22c5a04bc631015630343f28175181501d65fe8b3319a218cc055405381de025c035805302ea0282029c05302ea0302029c357009e00ec0be805315f232bc0538bcd02ea35b405f838f105e20a403a40a787ba02c2029c17d084e07b441e838f103635b40208052812f013c023806700b605f4213835703da20e41c7881d1ada01ac06c802c811b01b401440339cbe398c1908096801f02340534001800200cc0074035806a003a00dc01b001d0366000821281a70004239800e81a300041dc40218042003a05cc0b90281033e000820a8197000410640c981721b3a062c0010481027e000809e818706fc00740c18002077a05fc36f001d012e000804a817702e45f6403b800200ec007407580ea003a05bc767001d013e027800e816b02e408640b385c6003a058c795001d02be00083a6815b000414640ab98ea003a054c0010f39029e00080e2814b02e44fe40a3800240f2050c0b9041d027649b800e8137135c007409981721d7204bc00112b9003605c800c811f0424184408d81724f5a044c0b92871021e05c939a810b02e43ba4083817248e203ec0b9120901ee05c809a80ef03dc00740718186003a036c50b001d019e0008ce280c30004604405f8002338202dc0011999015e05c80ea80a704c4007405181720472026c001197d011e0008b3e808b000461f402d80022bca015c0011951006600780b9000205248718ce11812) (ReplayFast.packedGroup 4 0x2b0c37d82050021006e00b802b009a030c01640158076005c0118e43002a00ac0f4804c802b1cc439c8e61018a3972006c00f025e013c01d801703f61fc489180231bde397439c80d0800f12e41039279036e4c6402487d903750016001800f025e1edc2fa81cd009e21ac002801b040e017c0a7809929f5001601d805700823442001c00f025e000c3db83bd079e001c035809300c600ec01e8d11059e02ca001c00f01ae04bc03580910076013c0018175001e04bc00b80ef00c60224006808702ee37640b581d92a5200f2001c00501e2003c09790e326c601ac0318175219e000c0608041015200ec027809d015a3b3a002c00f025e16240378085000a024c01d804f002a01bc06b81f104221304028401592fe33d2002c06f001e164404285930b1204bc169811b022600544f5801f000a094c03f80250062081c224824a804b003c097859100de0b4c08d80150b26005c00f80050cd6062401d804f004a44640fd815f23be03746f78fb1050600ca012c00f025e164403782d3023600542c98017003e00143358025027e020c07d806b02ea029404f401f80aa03146a440158ae243c48d5807b002a00ec0ec804f1c9e009402580550d6a09a401b8e1c801f005c0bc801f0102080423081e300e6033406a949700b200f4014805d280a))) (q (ReplayFast.packedGroup 3 0x12e40bc85a7000a00346608b6d17ee183c05b8d1b176a30ac170800902c900360be863110960e8c05e40058006028400b8b2d16822c4457e815b0c120eb41f08b170016023c1cf87630f823a840108b088003000c05090e32a0e1e340038017098600140388001001a02bc5968b4116222c5c494815b0b961d8c01a8b0902ca2bf2006c0030142005c318817d01362fdc60583e10179001e00b8abb15c21e8454f4005805a0064023400380d6003c06b8003025e005c0028007009e003400a80bb017200440ba803c8023006c01d80170206087c0088ae1185601c41028ec11d9e1bec4e34011802e087c0f480c320ae) (q (ReplayFast.packedGroup 1 0x16b40608631001a009c3c68ce7075a0f844a18c45001631bc3b184251459001600b81468003000c05080172a0e438c3c680ef000e000401e80c7003a) (ReplayFast.packedGroup 0 0x5d4035800101de000c05080170026001411980030142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34294 : (runProg 6 (evenMask 217) (s34294,get4 s34294 0) p34294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h103 h104 h118 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s34294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R (R Z7641 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u96 (R u80 Z811 80) 96),Z4696,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u29 Z1568 29),Z5577,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6769,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u12 Z152 12),Z3591,(R (R Z7803 u104 104) u118 118),(R u12 Z152 12)⟩,⟨Z1017,(R (R Z4886 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨(R u49 Z2528 49),(R Z6912 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3823,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1261 29),Z5213,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨Z2754,(R (R Z7147 u104 104) u118 118),Z2754,Z2754⟩⟩,⟨⟨Z531,Z4247,Z531,Z531⟩,⟨Z1406,(R (R Z5415 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2214,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2214,Z2214⟩,⟨(R Z2993 u124 124),Z7353,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3401,(R (R (R Z7668 u24 24) u88 88) u118 118),(R u65 Z30 65)⟩,⟨Z901,(R (R Z4724 u60 60) u124 124),Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5621,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6813 u118 118),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3651,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u29 Z1044 29),Z5075,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5806,Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6953,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1327,(R (R Z5255 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6172,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R (R Z7227 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4374,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5464,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2239,Z6524,Z2239,Z2239⟩,⟨Z3045,Z7490,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R Z7718 u118 118),(R u65 Z64 65)⟩,⟨Z934,Z4774,Z934,Z934⟩,⟨Z1751,Z5648,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6839,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,⟨(R Z1121 u24 24),Z5122,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5850 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2617 113),(R Z6993 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,Z4011,Z429,Z429⟩,⟨Z1350,(R (R Z5310 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2159,(R (R Z6247 u24 24) u88 88),Z2159,Z2159⟩,⟨(R Z2863 u24 24),Z7254,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4504 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),Z5501,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,Z6580,Z2279,Z2279⟩,⟨(R u64 Z3169 64),Z7516,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7751,(R u1 Z102 1)⟩,⟨Z984,Z4831,Z984,Z984⟩,⟨(R u103 Z1796 103),Z5697,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2508 113),(R Z6859 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨(R Z1173 u24 24),(R (R Z5175 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5869 u60 60) u124 124),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2673,Z7066,Z2673,Z2673⟩⟩,⟨⟨Z491,Z4151,Z491,Z491⟩,⟨Z1384,Z5380,Z1384,Z1384⟩,⟨Z2179,(R (R Z6402 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2942,Z7310,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z712 80),Z4608,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1510 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),(R Z6743 u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),(R (R Z7572 u24 24) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R Z7646 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R Z4700 u60 60) u124 124),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5581 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2336 45),Z6773,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3613,(R Z7818 u118 118),(R u12 Z161 12)⟩,⟨Z1024,(R (R Z4891 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1831,Z5785,Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6922,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3847,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R (R Z6056 u24 24) u88 88),Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z7178,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z554,(R (R Z4304 u60 60) u124 124),Z554,Z554⟩,⟨Z1410,Z5425,Z1410,Z1410⟩,⟨Z2219,(R (R Z6472 u24 24) u88 88),Z2219,Z2219⟩,⟨Z2997,(R Z7357 u118 118),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R (R (R Z7678 u24 24) u88 88) u118 118),Z35⟩,⟨Z908,(R (R Z4728 u60 60) u124 124),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5634,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3671,Z218,Z218⟩,⟨(R u93 Z1077 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z5811 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2589 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3879,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1332,(R (R Z5282 u60 60) u124 124),Z1332,Z1332⟩,⟨(R u109 Z2116 109),(R (R Z6187 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),(R (R Z7231 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4411 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,(R Z6538 u104 104),Z2243,Z2243⟩,⟨(R Z3049 u124 124),Z7499,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z7734,(R u65 Z68 65)⟩,⟨Z953,Z4783,Z953,Z953⟩,⟨Z1757,Z5668,Z1757,Z1757⟩,⟨(R u64 Z2449 64),(R Z6843 u118 118),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z269,Z3716,Z269,Z269⟩,⟨(R (R Z1143 u88 88) u118 118),Z5132,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨(R Z2649 u60 60),Z7002,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4027,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5328,Z1355,Z1355⟩,⟨Z2164,Z6260,Z2164,Z2164⟩,⟨(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128),Z7262,(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4567,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5505,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6606 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R Z3206 u118 118) u128 128),Z7529,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z7769 u104 104),(R u65 Z116 65)⟩,⟨Z989,Z4859,Z989,Z989⟩,⟨(R u103 Z1808 103),Z5701,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2513 113),(R Z6864 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z296,Z3763,Z296,Z296⟩,⟨Z1190,(R (R Z5180 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z5964,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2678 u124 124),Z7088,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4167,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1390,(R (R Z5387 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2183,(R Z6420 u104 104),Z2183,Z2183⟩,⟨Z2965,Z7316,Z2965,Z2965⟩⟩,⟨⟨(R Z745 u16 16),Z4616,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5548 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2319 109),Z6753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3272 64),Z7582,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R (R (R Z7655 u24 24) u88 88) u118 118),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4711 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5592,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6795,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z179,Z3635,Z179,Z179⟩,⟨Z1031,Z4899,Z1031,Z1031⟩,⟨Z1835,Z5796,Z1835,Z1835⟩,⟨(R u113 Z2556 113),Z6929,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3854,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2049,(R Z6072 u104 104),Z2049,Z2049⟩,⟨Z2818,Z7204,Z2818,Z2818⟩⟩,⟨⟨Z558,Z4336,Z558,Z558⟩,⟨Z1415,Z5436,Z1415,Z1415⟩,⟨Z2224,(R (R Z6482 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3018,Z7368,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z7688,(R u1 Z40 1)⟩,⟨Z924,Z4754,Z924,Z924⟩,⟨Z1723,Z5638,Z1723,Z1723⟩,⟨(R u45 Z2395 45),(R (R Z6825 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z5097,Z1091,Z1091⟩,⟨(R Z1866 u104 104),Z5816,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2603 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3885,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1337,Z5299,Z1337,Z1337⟩,⟨Z2133,Z6200,Z2133,Z2133⟩,⟨(R u64 Z2842 64),Z7241,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4419,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1477 29),Z5480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2251 12),Z6548,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z7739,Z87⟩,⟨Z962,Z4806,Z962,Z962⟩,⟨Z1762,(R (R Z5677 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u80 Z2474 80),Z6849,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z281,Z3722,Z281,Z281⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z5154 u60 60) u124 124),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1940,(R (R Z5861 u60 60) u124 124),Z1940,Z1940⟩,⟨(R Z2653 u60 60),Z7016,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4040 u60 60) u124 124),Z459,Z459⟩,⟨Z1368,Z5347,Z1368,Z1368⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z7269 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4580 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5516,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2300 45),Z6640,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z7550,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7774 u104 104),(R u65 Z126 65)⟩,⟨Z997,(R (R Z4865 u60 60) u124 124),Z997,Z997⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R Z6875 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R Z1195 u88 88),Z5186,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),Z5996,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2719 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,(R (R Z4180 u60 60) u124 124),Z510,Z510⟩,⟨Z1394,Z5407,Z1394,Z1394⟩,⟨Z2189,(R (R Z6449 u24 24) u88 88),Z2189,Z2189⟩,⟨(R Z2972 u60 60),(R (R Z7332 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4667,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),Z5555,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z7618 u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4719,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5612,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u109 Z2360 109),Z6807,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3644,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1038 u88 88),Z4903,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1840,Z5800,Z1840,Z1840⟩,⟨Z2575,Z6948,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z345 103),Z3866,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1316,Z5248,Z1316,Z1316⟩,⟨(R Z2053 u39 39),(R (R Z6123 u24 24) u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2822,Z7212,Z2822,Z2822⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4360 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1440 96),Z5441,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6500,Z2235,Z2235⟩,⟨Z3041,(R Z7378 u118 118),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7706 u104 104),(R u1 Z44 1)⟩,⟨Z930,Z4764,Z930,Z930⟩,⟨Z1736,(R (R Z5644 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2411 109),Z6830,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨(R Z1117 u24 24),Z5110,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5842,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2613 113),Z6982,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3991,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1345,(R (R Z5304 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2152,Z6224,Z2152,Z2152⟩,⟨(R u64 Z2851 64),(R Z7249 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4460 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2263 u60 60),(R Z6570 u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7508 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R Z7745 u104 104),(R u1 Z92 1)⟩,⟨Z971,Z4812,Z971,Z971⟩,⟨(R Z1787 u39 39),Z5693,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2492 49),Z6854,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨Z1167,(R (R Z5162 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1957,Z5865,Z1957,Z1957⟩,⟨Z2664,Z7054,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z471 12),Z4123,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1380,Z5373,Z1380,Z1380⟩,⟨Z2175,Z6360,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z7278 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4588,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5523,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2307 45),(R Z6723 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3255,(R (R Z7567 u24 24) u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7784,(R u65 Z130 65)⟩,⟨Z1004,(R (R Z4873 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1823,(R (R Z5771 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6903,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z3799,Z314,Z314⟩,⟨(R Z1199 u88 88),(R (R Z5191 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6006,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2744,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u12 Z517 12),Z4215,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1401,Z5411,Z1401,Z1401⟩,⟨Z2209,(R (R Z6456 u24 24) u88 88),Z2209,Z2209⟩,⟨Z2989,(R (R Z7337 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z776,Z4687,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5571,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z6762,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,(R (R Z7637 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R (R Z7643 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u80 Z812 80),(R (R Z4697 u60 60) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1569 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z6770,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u12 Z155 12),Z3593,(R Z7805 u104 104),(R u12 Z155 12)⟩,⟨Z1018,Z4887,Z1018,Z1018⟩,⟨Z1828,Z5782,Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z6914,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z3829,Z329,Z329⟩,⟨(R u29 Z1266 29),Z5215,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨Z2757,(R Z7158 u118 118),Z2757,Z2757⟩⟩,⟨⟨Z538,Z4248,Z538,Z538⟩,⟨Z1407,(R (R Z5416 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2215,(R (R Z6466 u24 24) u88 88),Z2215,Z2215⟩,⟨(R Z2994 u124 124),(R Z7354 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R (R Z7670 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z904,(R (R Z4725 u60 60) u124 124),Z904,Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5622 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2365 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3652,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u29 Z1057 29),Z5081,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,(R (R Z5808 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z6955,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z3876,Z357,Z357⟩,⟨Z1328,(R (R Z5274 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2107,Z6180,Z2107,Z2107⟩,⟨(R u103 Z2830 103),(R (R Z7228 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4399,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1468 29),Z5469,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6528,Z2240,Z2240⟩,⟨(R Z3046 u124 124),Z7491,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7719,(R u65 Z65 65)⟩,⟨Z936,Z4775,Z936,Z936⟩,⟨Z1752,(R (R Z5650 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6840 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,⟨Z1127,(R (R Z5124 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1924,(R (R Z5851 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2626,Z6994,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4015,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R (R Z5311 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2160,(R (R Z6248 u24 24) u88 88),Z2160,Z2160⟩,⟨(R (R (R Z2887 u104 104) u118 118) u128 128),(R Z7257 u104 104),(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R (R Z2887 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4510,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5502,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6584 u118 118),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 Z3171 64),Z7522,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,(R Z7754 u118 118),(R u1 Z103 1)⟩,⟨Z985,(R (R Z4835 u60 60) u124 124),Z985,Z985⟩,⟨(R u103 Z1797 103),Z5698,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2509 113),(R Z6860 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1174,Z5176,Z1174,Z1174⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5870 u60 60) u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2675 u124 124),Z7082,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z492,Z4155,Z492,Z492⟩,⟨Z1385,Z5381,Z1385,Z1385⟩,⟨Z2180,(R (R Z6404 u24 24) u88 88),Z2180,Z2180⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨Z715,(R (R Z4611 u60 60) u124 124),Z715,Z715⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5531,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2316 109),Z6746,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R (R (R Z7573 u24 24) u88 88) u118 118),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3366,(R (R (R Z7652 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z4701,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5584 u60 60) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u45 Z2337 45),Z6777,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z164,Z3620,Z7820,Z164⟩,⟨Z1025,(R (R Z4895 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1832,(R (R Z5786 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6923,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3848,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2046,Z6062,Z2046,Z2046⟩,⟨Z2815,(R Z7180 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨Z1411,Z5426,Z1411,Z1411⟩,⟨Z2220,(R (R (R Z6474 u24 24) u88 88) u118 118),Z2220,Z2220⟩,⟨(R Z2998 u124 124),Z7360,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R (R (R Z7679 u24 24) u88 88) u118 118),(R u1 Z36 1)⟩,⟨Z920,Z4731,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5635 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2385 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5813,Z1860,Z1860⟩,⟨(R u49 Z2590 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3880,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1333,Z5294,Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,(R (R Z7232 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4412 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,(R Z6540 u104 104),Z2244,Z2244⟩,⟨(R Z3050 u124 124),(R (R Z7501 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7735,(R u65 Z69 65)⟩,⟨Z954,(R (R Z4796 u60 60) u124 124),Z954,Z954⟩,⟨Z1759,(R (R Z5669 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u64 Z2452 64),Z6845,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z270,Z3718,Z270,Z270⟩,⟨(R (R Z1144 u88 88) u118 118),Z5133,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1931,Z5856,Z1931,Z1931⟩,⟨(R Z2650 u60 60),(R Z7009 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4035,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5335,Z1356,Z1356⟩,⟨Z2165,(R Z6264 u104 104),Z2165,Z2165⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7265 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z671,Z4575,Z671,Z671⟩,⟨(R u93 Z1495 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R Z6608 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3207 u128 128),Z7532,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R Z7770 u104 104),(R u65 Z117 65)⟩,⟨Z991,Z4862,Z991,Z991⟩,⟨(R u103 Z1809 103),(R (R Z5702 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2514 113),(R Z6869 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z297,Z3764,Z297,Z297⟩,⟨Z1191,Z5183,Z1191,Z1191⟩,⟨(R u103 Z2016 103),(R (R Z5982 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2679 u124 124),Z7089,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4175,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1391,Z5399,Z1391,Z1391⟩,⟨Z2184,Z6424,Z2184,Z2184⟩,⟨(R Z2968 u60 60),(R (R Z7320 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4619,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5549,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z6754,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3278 64),(R Z7583 u118 118),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4712 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5593,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z180,Z3639,Z180,Z180⟩,⟨Z1035,Z4900,Z1035,Z1035⟩,⟨Z1836,Z5797,Z1836,Z1836⟩,⟨(R u113 Z2557 113),Z6930,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3855,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨Z2050,Z6075,Z2050,Z2050⟩,⟨(R u103 Z2819 103),Z7205,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4356,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),Z5438,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,(R (R Z6484 u24 24) u88 88),Z2225,Z2225⟩,⟨(R Z3023 u60 60),(R Z7371 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z7689 u104 104),(R u1 Z41 1)⟩,⟨Z925,Z4755,Z925,Z925⟩,⟨Z1733,Z5639,Z1733,Z1733⟩,⟨(R u45 Z2398 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5098,Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z5838,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2604 113),(R (R (R Z6977 u24 24) u88 88) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z3979,Z380,Z380⟩,⟨Z1341,(R (R Z5300 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨Z2843,Z7242,Z2843,Z2843⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4452,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1483 29),Z5490,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2255 12),(R Z6552 u118 118),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7505 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,(R Z7741 u104 104),(R u1 Z89 1)⟩,⟨Z967,Z4809,Z967,Z967⟩,⟨Z1763,Z5688,Z1763,Z1763⟩,⟨(R (R Z2482 u104 104) u128 128),Z6850,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z282,Z3724,Z282,Z282⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R Z2654 u60 60),(R Z7017 u118 118),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u12 Z460 12),Z4043,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,(R (R Z5349 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2172,Z6288,Z2172,Z2172⟩,⟨(R u49 Z2901 49),(R Z7273 u118 118),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z694 u16 16),Z4583,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5517,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),(R Z6656 u118 118),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3216 64),(R Z7552 u118 118),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z7776,(R u65 Z127 65)⟩,⟨Z998,Z4869,Z998,Z998⟩,⟨Z1820,Z5754,Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6887,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z303,Z3794,Z303,Z303⟩,⟨(R Z1196 u88 88),(R (R Z5187 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5998 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2720 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4183,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1395,Z5408,Z1395,Z1395⟩,⟨Z2197,(R (R Z6450 u24 24) u88 88),Z2197,Z2197⟩,⟨Z2978,(R (R Z7333 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z756 80),Z4671,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2324 109),Z6758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R (R Z7633 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z883,Z4720,Z883,Z883⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5614 u60 60) u124 124),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u109 Z2361 109),Z6809,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3645,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1040 u88 88),Z5068,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,Z5802,Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6949,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3868,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨(R Z2055 u39 39),(R (R Z6124 u24 24) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2823 103),Z7213,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4364,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,Z5442,Z1441,Z1441⟩,⟨Z2236,(R Z6504 u104 104),Z2236,Z2236⟩,⟨Z3042,Z7381,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R (R Z7707 u104 104) u118 118),(R u1 Z45 1)⟩,⟨Z931,(R (R Z4765 u60 60) u124 124),Z931,Z931⟩,⟨Z1737,Z5645,Z1737,Z1737⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6831 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z251,Z3703,Z251,Z251⟩,⟨(R Z1118 u24 24),(R (R Z5112 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5844 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R Z6984 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3992,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨Z2852,Z7250,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4466,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,(R Z6572 u104 104),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7509 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R Z7746 u104 104),(R u1 Z99 1)⟩,⟨Z979,Z4822,Z979,Z979⟩,⟨(R Z1788 u39 39),Z5694,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2505 49),(R Z6856 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨(R Z1169 u24 24),Z5163,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,(R (R Z5866 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2666,(R (R Z7056 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u12 Z472 12),Z4130,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨Z2176,Z6378,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z7284 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4595,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z6724,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3258 u128 128),(R (R Z7568 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3577,(R Z7797 u104 104),Z139⟩,⟨Z1005,Z4874,Z1005,Z1005⟩,⟨Z1824,(R (R Z5776 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2524 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3800,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨(R (R u103 Z2027 103) u104 104),Z6008,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2748,(R (R Z7111 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4242 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1402,(R (R Z5412 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2210,(R (R Z6458 u24 24) u88 88),Z2210,Z2210⟩,⟨Z2990,(R (R Z7341 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z805 80),Z4688,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1565 29),Z5573,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z6766,Z2329,Z2329⟩,⟨Z3328,(R (R (R Z7638 u24 24) u88 88) u118 118),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R (R Z7644 u24 24) u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R Z4698 u60 60) u124 124),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5579,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2334 45),(R Z6771 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u12 Z158 12),Z3594,(R (R Z7808 u104 104) u118 118),(R u12 Z158 12)⟩,⟨Z1019,Z4888,Z1019,Z1019⟩,⟨Z1829,(R (R Z5783 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6918,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3830,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1267 29),Z5216,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2043,Z6048,Z2043,Z2043⟩,⟨Z2787,(R (R Z7176 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z550,Z4251,Z550,Z550⟩,⟨Z1408,Z5417,Z1408,Z1408⟩,⟨Z2217,(R (R Z6468 u24 24) u88 88),Z2217,Z2217⟩,⟨(R Z2995 u124 124),Z7355,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R (R (R Z7673 u24 24) u88 88) u118 118),(R u65 Z32 65)⟩,⟨Z906,(R (R Z4726 u60 60) u124 124),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,(R (R Z6819 u24 24) u88 88),Z2381,Z2381⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨(R u93 Z1070 93),Z5083,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5809,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6957,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,⟨Z1329,Z5279,Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z6184,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R (R Z7229 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z574 12),Z4407,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1469 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,⟨(R Z3047 u124 124),Z7495,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R Z7723 u118 118),(R u65 Z66 65)⟩,⟨Z941,(R (R Z4781 u60 60) u124 124),Z941,Z941⟩,⟨Z1755,(R (R Z5651 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2424 109),Z6841,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z263,Z3712,Z263,Z263⟩,⟨Z1138,Z5125,Z1138,Z1138⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,⟨Z2628,Z6995,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5322,Z1353,Z1353⟩,⟨Z2161,Z6252,Z2161,Z2161⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z7258,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6596,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3183,Z7524,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7756,(R u1 Z104 1)⟩,⟨Z986,Z4839,Z986,Z986⟩,⟨(R u103 Z1798 103),(R (R Z5699 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2510 113),(R Z6861 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z294,Z3760,Z294,Z294⟩,⟨Z1186,Z5177,Z1186,Z1186⟩,⟨(R Z1975 u118 118),Z5871,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2676 u124 124),(R (R Z7083 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z502,Z4156,Z502,Z502⟩,⟨Z1388,Z5385,Z1388,Z1388⟩,⟨Z2181,Z6408,Z2181,Z2181⟩,⟨Z2953,Z7313,Z2953,Z2953⟩⟩,⟨⟨Z722,(R (R Z4612 u60 60) u124 124),Z722,Z722⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5542,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2317 109),Z6748,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3266 64),(R (R Z7575 u24 24) u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R (R Z7653 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u80 (R Z825 u76 76) 80),Z4704,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6793,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,Z3632,(R Z7833 u118 118),Z174⟩,⟨Z1029,Z4896,Z1029,Z1029⟩,⟨Z1833,(R (R Z5787 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6924 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3849,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z6064,Z2047,Z2047⟩,⟨(R u103 Z2816 103),Z7181,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z556,Z4334,Z556,Z556⟩,⟨Z1412,(R (R Z5428 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2222,(R (R (R Z6476 u24 24) u88 88) u118 118),Z2222,Z2222⟩,⟨Z2999,(R Z7362 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R (R (R Z7680 u24 24) u88 88) u118 118),(R u1 Z37 1)⟩,⟨Z921,Z4732,Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R (R Z5814 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3881,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1335,(R (R Z5295 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6192,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R (R Z7235 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z581 12),Z4415,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1474 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2246 12),Z6544,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3051,(R (R Z7502 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z7736 u118 118),(R u65 Z70 65)⟩,⟨Z959,Z4799,Z959,Z959⟩,⟨Z1760,Z5674,Z1760,Z1760⟩,⟨(R Z2457 u16 16),Z6846,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z276,Z3719,Z276,Z276⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z5135 u60 60) u124 124),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1936,(R (R Z5857 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2651,(R Z7010 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4038 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,(R (R Z5337 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2166,Z6270,Z2166,Z2166⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128),(R Z7266 u104 104),(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z688,Z4576,Z688,Z688⟩,⟨(R u93 Z1496 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R (R Z6612 u104 104) u118 118),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7533,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R (R Z7771 u104 104) u118 118),(R u65 Z118 65)⟩,⟨Z992,Z4863,Z992,Z992⟩,⟨Z1815,(R (R Z5705 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6871,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3773,Z298,Z298⟩,⟨Z1192,(R (R Z5184 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u103 Z2019 103),(R (R Z5984 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2680 u124 124),(R Z7090 u118 118),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4178 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1392,(R (R Z5400 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2185,(R Z6432 u118 118),Z2185,Z2185⟩,⟨(R Z2969 u60 60),Z7322,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4663 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5550,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),Z6755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z7606 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4715,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),(R Z6801 u118 118),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z183,Z3641,Z183,Z183⟩,⟨(R Z1036 u88 88),(R (R Z4901 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,Z5798,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6946,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3857,Z343,Z343⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨(R Z2051 u39 39),(R Z6084 u118 118),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2820,Z7209,Z2820,Z2820⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4358 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1421 12),Z5439,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2230,(R (R Z6488 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3037,(R (R Z7372 u104 104) u118 118),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z7692 u118 118),(R u1 Z42 1)⟩,⟨Z926,Z4761,Z926,Z926⟩,⟨Z1734,(R (R Z5640 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u109 Z2409 109),(R (R Z6827 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,(R (R Z5099 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1869 u104 104),Z5839,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2605 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3980,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1342,Z5302,Z1342,Z1342⟩,⟨Z2150,Z6210,Z2150,Z2150⟩,⟨Z2846,(R Z7243 u118 118),Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4458 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2257 12),Z6560,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7506 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R Z7742 u104 104),(R u1 Z90 1)⟩,⟨Z968,(R (R Z4810 u60 60) u124 124),Z968,Z968⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨(R u49 Z2490 49),(R Z6851 u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3726,Z283,Z283⟩,⟨Z1160,Z5159,Z1160,Z1160⟩,⟨Z1946,(R (R Z5863 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2660,Z7039,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z463 12),Z4044,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1370,Z5358,Z1370,Z1370⟩,⟨Z2173,(R (R Z6354 u24 24) u88 88),Z2173,Z2173⟩,⟨(R u113 Z2921 113),Z7275,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4584,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R (R Z5518 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3218 64),Z7554,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7779,(R u65 Z128 65)⟩,⟨Z999,Z4871,Z999,Z999⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z306,Z3795,Z306,Z306⟩,⟨(R Z1197 u88 88),Z5188,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2731 u118 118),(R (R Z7108 u24 24) u88 88),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z512,Z4184,Z512,Z512⟩,⟨Z1396,(R (R Z5409 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2198,(R (R Z6452 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2979,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z757 80),Z4679,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),Z5557,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2325 109),(R Z6759 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z894,(R (R Z4722 u60 60) u124 124),Z894,Z894⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5618,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u109 Z2362 109),(R Z6810 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z190,Z3647,Z190,Z190⟩,⟨(R Z1041 u88 88),Z5069,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,Z5803,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6950,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3873,Z347,Z347⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨Z2056,(R Z6140 u104 104),Z2056,Z2056⟩,⟨(R u103 Z2827 103),Z7216,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4367,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u96 Z1444 96),Z5449,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,Z6508,Z2237,Z2237⟩,⟨Z3043,(R Z7383 u118 118),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7708 u104 104),(R u65 Z62 65)⟩,⟨Z932,Z4767,Z932,Z932⟩,⟨Z1749,Z5646,Z1749,Z1749⟩,⟨(R u109 Z2420 109),Z6832,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z256,Z3706,Z256,Z256⟩,⟨(R Z1119 u24 24),Z5114,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1906 109),Z5846,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R Z6987 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z3999,Z406,Z406⟩,⟨Z1348,Z5306,Z1348,Z1348⟩,⟨Z2157,Z6244,Z2157,Z2157⟩,⟨(R u64 Z2854 64),Z7251,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4502 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),Z5499,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2270,Z6576,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7510 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7748,(R u1 Z100 1)⟩,⟨Z980,(R (R Z4823 u60 60) u124 124),Z980,Z980⟩,⟨Z1789,(R (R Z5695 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2506 113),(R Z6857 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3741,Z290,Z290⟩,⟨(R Z1170 u24 24),Z5173,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5867 u60 60) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2667,(R Z7060 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u12 Z475 12),Z4132,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1382,Z5378,Z1382,Z1382⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7307,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4599,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1508 29),Z5527,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),(R Z6726 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),(R (R (R Z7570 u24 24) u88 88) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R (R Z7798 u104 104) u118 118),Z141⟩,⟨Z1009,Z4875,Z1009,Z1009⟩,⟨Z1825,Z5778,Z1825,Z1825⟩,⟨(R u49 Z2525 49),(R Z6909 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3811,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6012 u118 118),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2749,(R (R Z7112 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4243 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1403,Z5413,Z1403,Z1403⟩,⟨Z2211,(R (R Z6460 u24 24) u88 88),Z2211,Z2211⟩,⟨Z2991,(R Z7345 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4691,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u29 Z1566 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z7639 u24 24) u88 88),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R (R Z7645 u24 24) u88 88),(R u1 Z11 1)⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R Z4699 u60 60) u124 124),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5580,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2335 45),Z6772,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3595,(R (R Z7809 u104 104) u118 118),(R u12 Z159 12)⟩,⟨Z1023,Z4889,Z1023,Z1023⟩,⟨Z1830,Z5784,Z1830,Z1830⟩,⟨(R u49 Z2531 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3843,Z332,Z332⟩,⟨(R u93 Z1281 93),Z5218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R (R Z6054 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2796,Z7177,Z2796,Z2796⟩⟩,⟨⟨Z551,(R (R Z4302 u60 60) u124 124),Z551,Z551⟩,⟨Z1409,Z5419,Z1409,Z1409⟩,⟨Z2218,(R (R Z6470 u24 24) u88 88),Z2218,Z2218⟩,⟨(R Z2996 u124 124),Z7356,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R (R Z7674 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z907,(R (R Z4727 u60 60) u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5633,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R (R Z6820 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5084,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5810,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,⟨Z1330,Z5281,Z1330,Z1330⟩,⟨(R u109 Z2115 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4410 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1470 29),Z5474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z6536,Z2242,Z2242⟩,⟨(R Z3048 u124 124),(R Z7496 u118 118),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R Z7733 u104 104),(R u65 Z67 65)⟩,⟨Z942,Z4782,Z942,Z942⟩,⟨Z1756,Z5652,Z1756,Z1756⟩,⟨Z2435,Z6842,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨(R Z1142 u88 88),Z5126,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1927,(R (R Z5854 u60 60) u124 124),Z1927,Z1927⟩,⟨Z2647,(R Z7001 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z441 65),Z4023,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5324 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2162,Z6256,Z2162,Z2162⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),Z7259,(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4563,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5504,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6604 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7525,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R Z7760 u118 118),(R u65 Z115 65)⟩,⟨Z988,(R (R Z4846 u60 60) u124 124),Z988,Z988⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6863,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z295,Z3761,Z295,Z295⟩,⟨Z1187,Z5179,Z1187,Z1187⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5872 u60 60) u124 124),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2677,Z7085,Z2677,Z2677⟩⟩,⟨⟨Z503,Z4163,Z503,Z503⟩,⟨Z1389,Z5386,Z1389,Z1389⟩,⟨Z2182,Z6416,Z2182,Z2182⟩,⟨Z2964,Z7314,Z2964,Z2964⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5547,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2318 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3267 64),(R (R Z7576 u24 24) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R Z7654 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5586,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3633,(R Z7834 u118 118),Z177⟩,⟨Z1030,(R (R Z4898 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1834,Z5788,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6925,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3850,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5231,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,(R Z6070 u104 104),Z2048,Z2048⟩,⟨Z2817,(R (R Z7203 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z557,Z4335,Z557,Z557⟩,⟨Z1413,Z5434,Z1413,Z1413⟩,⟨Z2223,(R (R Z6480 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3011,Z7364,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R (R Z7683 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z922,Z4751,Z922,Z922⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u45 Z2394 45),(R (R (R Z6824 u24 24) u88 88) u118 118),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z5096,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u104 104),(R (R Z5815 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2602 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3882,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1336,Z5298,Z1336,Z1336⟩,⟨(R u109 Z2128 109),Z6196,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,(R Z7240 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z585 12),Z4416,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1476 29),Z5479,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2249 12),Z6546,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7503 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7738,(R u65 Z71 65)⟩,⟨Z960,Z4804,Z960,Z960⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨(R u80 Z2468 80),(R Z6848 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z277,Z3721,Z277,Z277⟩,⟨(R Z1146 u118 118),Z5153,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1937,(R (R Z5860 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2652 u60 60),(R (R Z7011 u104 104) u118 118),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,(R (R Z4039 u60 60) u124 124),Z455,Z455⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨Z2893,(R (R Z7267 u104 104) u118 118),Z2893,Z2893⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4579 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),Z5508,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6632,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3209 u118 118),Z7546,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R Z7773 u104 104),(R u65 Z125 65)⟩,⟨Z993,Z4864,Z993,Z993⟩,⟨Z1818,(R (R Z5706 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R Z6874 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z299,Z3774,Z299,Z299⟩,⟨Z1193,Z5185,Z1193,Z1193⟩,⟨(R u103 Z2020 103),Z5992,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u49 Z2682 49),Z7091,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4179 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1393,(R (R Z5405 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2187,Z6440,Z2187,Z2187⟩,⟨(R Z2970 u60 60),Z7323,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4664 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5554,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),(R Z6756 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7607 u104 104) u118 118),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R (R (R (R Z7662 u24 24) u88 88) u104 104) u118 118),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4716,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5597,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z186,Z3642,Z186,Z186⟩,⟨(R Z1037 u88 88),(R (R Z4902 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,(R (R Z5799 u60 60) u124 124),Z1838,Z1838⟩,⟨(R Z2574 u118 118),(R (R Z6947 u24 24) u88 88),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u103 Z344 103),Z3861,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1309,(R (R Z5244 u60 60) u124 124),Z1309,Z1309⟩,⟨(R Z2052 u39 39),(R (R Z6122 u24 24) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2821 103),(R Z7210 u118 118),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4359 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z5440 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2233,Z6496,Z2233,Z2233⟩,⟨Z3038,(R Z7375 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7697 u104 104),(R u1 Z43 1)⟩,⟨Z927,Z4763,Z927,Z927⟩,⟨Z1735,Z5643,Z1735,Z1735⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6829,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z244,Z3694,Z244,Z244⟩,⟨(R Z1116 u24 24),Z5103,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u104 104),(R (R Z5840 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2612 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3983,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1344,Z5303,Z1344,Z1344⟩,⟨Z2151,Z6222,Z2151,Z2151⟩,⟨(R u64 Z2848 64),Z7248,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4459 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2260 12),Z6564,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7507 u24 24) u88 88) u118 118),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R (R Z7743 u104 104) u118 118),(R u1 Z91 1)⟩,⟨Z970,Z4811,Z970,Z970⟩,⟨(R Z1786 u39 39),(R (R Z5690 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2491 49),Z6853,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3729,Z285,Z285⟩,⟨Z1164,Z5160,Z1164,Z1164⟩,⟨Z1948,Z5864,Z1948,Z1948⟩,⟨Z2661,(R (R Z7041 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,⟨Z1375,(R (R Z5360 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2174,(R (R Z6356 u24 24) u88 88),Z2174,Z2174⟩,⟨(R u113 Z2927 113),Z7276,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,Z4587,Z696,Z696⟩,⟨(R u29 Z1505 29),Z5520,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6721,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z7562,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R Z7782 u118 118),(R u65 Z129 65)⟩,⟨Z1003,Z4872,Z1003,Z1003⟩,⟨Z1822,(R (R Z5758 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2522,Z6901,Z2522,Z2522⟩⟩,⟨⟨Z308,Z3797,Z308,Z308⟩,⟨(R Z1198 u88 88),(R (R Z5190 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6004,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2743,(R (R Z7109 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z513 12),Z4187,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1400,Z5410,Z1400,Z1400⟩,⟨Z2199,(R (R Z6454 u24 24) u88 88),Z2199,Z2199⟩,⟨Z2982,(R (R Z7336 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z767,(R (R Z4683 u60 60) u124 124),Z767,Z767⟩,⟨Z1553,(R (R Z5569 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6761,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R (R Z7636 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3399,(R (R Z7667 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z900,(R (R Z4723 u60 60) u124 124),Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),Z6812,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3649,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1042,(R (R Z5070 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1848,(R (R Z5804 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6952,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1323,Z5254,Z1323,Z1323⟩,⟨Z2083,Z6171,Z2083,Z2083⟩,⟨Z2828,Z7224,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z568 12),Z4370,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u96 Z1450 96),(R (R Z5451 u60 60) u124 124),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z6512,Z2238,Z2238⟩,⟨Z3044,(R (R Z7489 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7709 u104 104),(R u65 Z63 65)⟩,⟨Z933,Z4770,Z933,Z933⟩,⟨Z1750,(R (R Z5647 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2421 109),Z6833,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z260,Z3707,Z260,Z260⟩,⟨Z1120,Z5118,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5847 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),Z6992,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R (R Z5307 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2158,(R (R Z6246 u24 24) u88 88),Z2158,Z2158⟩,⟨(R u64 Z2857 64),(R Z7252 u118 118),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4503 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z6578,Z2273,Z2273⟩,⟨Z3158,Z7512,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R Z7749 u118 118),(R u1 Z101 1)⟩,⟨Z983,Z4825,Z983,Z983⟩,⟨(R Z1791 u39 39),Z5696,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2507 113),(R (R Z6858 u104 104) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨(R Z1172 u24 24),Z5174,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1972 u104 104),Z5868,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2670,Z7064,Z2670,Z2670⟩⟩,⟨⟨Z478,Z4135,Z478,Z478⟩,⟨Z1383,(R (R Z5379 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2178,Z6392,Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4601,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1509 29),Z5528,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),(R (R Z7571 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3589,(R Z7800 u104 104),(R u12 Z146 12)⟩,⟨(R Z1015 u24 24),Z4885,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1826,(R (R Z5780 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z6910,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3821,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u29 Z1260 29),Z5209,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2029 103),Z6018,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2750,(R (R (R Z7113 u24 24) u88 88) u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4244 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1404,Z5414,Z1404,Z1404⟩,⟨Z2212,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2212,Z2212⟩,⟨Z2992,Z7346,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z807 80),Z4694,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1567 29),Z5576,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z6768,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R (R Z7640 u24 24) u88 88),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34294 ok34294)
